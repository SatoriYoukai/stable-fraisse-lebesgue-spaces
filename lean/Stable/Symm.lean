import Stable.Basic

/-!
# Finite symmetrization for arbitrary test families

All averages are finite. A test may depend on the sample and on all signs.
Using two tests per bad sample avoids any assumption that a supremum is attained.
-/

noncomputable section
open scoped BigOperators

namespace Stable

variable {I S X : Type} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S]

/-- One coordinate of a uniform tuple has the uniform law. -/
private theorem expect_coordinate (i : I) (g : S → ℝ) :
    (𝔼 t : I → S, g (t i)) = (𝔼 v, g v) := by
  calc
    _ = (𝔼 p : S × ({j : I // j ≠ i} → S), g p.1) :=
      Fintype.expect_equiv (Equiv.funSplitAt i S) _ _ (fun _ => rfl)
    _ = (𝔼 v, 𝔼 _t : {j : I // j ≠ i} → S, g v) :=
      Finset.expect_product _ _ (fun p => g p.1)
    _ = _ := by simp_rw [Fintype.expect_const]

omit [Fintype S] [Nonempty S] in
/-- Switching the sign vector also switches the direction of the estimate. -/
private theorem signed_abs (f : S → X → ℝ) (B : ℝ)
    (h : ∀ (s : I → S) (y : (I → Bool) → X),
      (𝔼 σ : I → Bool, ∑ i, sign (σ i) * f (s i) (y σ)) ≤ B)
    (s : I → S) (y : (I → Bool) → X) :
    |𝔼 σ : I → Bool, ∑ i, sign (σ i) * f (s i) (y σ)| ≤ B := by
  let flip : (I → Bool) → (I → Bool) := fun σ i => !(σ i)
  have hf : Function.Involutive flip := by
    intro σ
    funext i
    simp [flip]
  have hm : (𝔼 σ : I → Bool, ∑ i, sign (σ i) * f (s i) (y (flip σ))) =
      -(𝔼 σ : I → Bool, ∑ i, sign (σ i) * f (s i) (y σ)) := by
    rw [← Finset.expect_neg_distrib]
    apply Fintype.expect_bijective flip hf.bijective
    intro σ
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases he : σ i <;> simp [flip, sign, he]
  have hneg := h s (fun σ => y (flip σ))
  rw [hm] at hneg
  exact abs_le.mpr ⟨by linarith only [hneg], h s y⟩

/-- Independently exchange a sample coordinate with its ghost if the sign is negative. -/
private def mix (σ : I → Bool) (p : (I → S) × (I → S)) : (I → S) × (I → S) :=
  (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)

omit [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S] in
private theorem mix_involutive (σ : I → Bool) :
    Function.Involutive (mix (S := S) σ) := by
  intro p
  apply Prod.ext <;> funext i <;> cases he : σ i <;> simp [mix, he]

/-- The mean centered error of any sample-dependent test has size at most twice
the one-sided signed bound. -/
private theorem selected_error (f : S → X → ℝ) (B : ℝ)
    (h : ∀ (s : I → S) (y : (I → Bool) → X),
      (𝔼 σ : I → Bool, ∑ i, sign (σ i) * f (s i) (y σ)) ≤ B)
    (u : (I → S) → X) :
    |𝔼 s : I → S, ((∑ i, f (s i) (u s)) -
      (Fintype.card I : ℝ) * (𝔼 v, f v (u s)))| ≤ 2 * B := by
  let D : (I → S) × (I → S) → ℝ := fun p =>
    (∑ i, f (p.1 i) (u p.1)) - ∑ i, f (p.2 i) (u p.1)
  have hghost (s : I → S) : (𝔼 t, D (s, t)) =
      (∑ i, f (s i) (u s)) - (Fintype.card I : ℝ) * (𝔼 v, f v (u s)) := by
    dsimp only [D]
    rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_sum_comm]
    simp_rw [fun i : I => expect_coordinate i (fun v => f v (u s))]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmix (σ : I → Bool) : (𝔼 p, D (mix σ p)) = (𝔼 p, D p) :=
    Fintype.expect_bijective (mix σ) (mix_involutive σ).bijective _ D (fun _ => rfl)
  calc
    _ = |𝔼 p, D p| := by
      rw [show (𝔼 p, D p) = (𝔼 s, 𝔼 t, D (s, t)) from Finset.expect_product _ _ D]
      simp_rw [hghost]
    _ = |𝔼 p, 𝔼 σ : I → Bool, D (mix σ p)| := by
      rw [Finset.expect_comm]
      simp_rw [hmix, Fintype.expect_const]
    _ ≤ 𝔼 p, |𝔼 σ : I → Bool, D (mix σ p)| := Finset.abs_expect_le _ _
    _ ≤ 2 * B := by
      apply Finset.expect_le Finset.univ_nonempty
      intro p _
      let y : (I → Bool) → X := fun σ => u (mix σ p).1
      let A : (I → S) → (I → Bool) → ℝ := fun s σ =>
        ∑ i, sign (σ i) * f (s i) (y σ)
      have heq (σ : I → Bool) : D (mix σ p) = A p.1 σ - A p.2 σ := by
        dsimp only [D, A, y]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases he : σ i <;> simp [mix, sign, he]
        ring
      simp_rw [heq]
      rw [Finset.expect_sub_distrib]
      calc
        _ ≤ |𝔼 σ, A p.1 σ| + |𝔼 σ, A p.2 σ| := abs_sub _ _
        _ ≤ B + B := add_le_add (signed_abs f B h p.1 y) (signed_abs f B h p.2 y)
        _ = 2 * B := (two_mul B).symm

/-- A one-sided signed estimate yields one sample controlling every test at once. -/
theorem symmetrize (f : S → X → ℝ) (x₀ : X) (h₀ : ∀ v, f v x₀ = 0) (B : ℝ)
    (h : ∀ (s : I → S) (y : (I → Bool) → X),
      (𝔼 σ : I → Bool, ∑ i, sign (σ i) * f (s i) (y σ)) ≤ B) :
    ∃ s : I → S, ∀ x, |(∑ i, f (s i) x) -
      (Fintype.card I : ℝ) * (𝔼 v, f v x)| ≤ 4 * B := by
  classical
  let d : (I → S) → X → ℝ := fun s x =>
    (∑ i, f (s i) x) - (Fintype.card I : ℝ) * (𝔼 v, f v x)
  have hd (s : I → S) : d s x₀ = 0 := by simp [d, h₀]
  by_contra! hbad
  -- Place the witness on the appropriate side, filling the other with the zero test.
  have witnesses (s : I → S) : ∃ x y, 4 * B < d s x - d s y := by
    obtain ⟨z, hz⟩ := hbad s
    change 4 * B < |d s z| at hz
    rcases le_total 0 (d s z) with hpos | hneg
    · exact ⟨z, x₀, by simpa only [hd, sub_zero, abs_of_nonneg hpos] using hz⟩
    · exact ⟨x₀, z, by simpa only [hd, zero_sub, abs_of_nonpos hneg] using hz⟩
  choose x y hxy using witnesses
  have bound : (𝔼 s, (d s (x s) - d s (y s))) ≤ 4 * B := by
    rw [Finset.expect_sub_distrib]
    have hx : |𝔼 s, d s (x s)| ≤ 2 * B := selected_error f B h x
    have hy : |𝔼 s, d s (y s)| ≤ 2 * B := selected_error f B h y
    linarith only [(abs_le.mp hx).2, (abs_le.mp hy).1]
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty bound
  exact (hxy s).not_ge hs

end Stable
