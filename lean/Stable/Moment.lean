import Stable.Basic

/-! Second and fourth moments of real Rademacher sums over the uniform Boolean cube. -/

noncomputable section
namespace Stable
open scoped BigOperators

variable {n : ℕ}

private def flipBit (i : Fin n) (s : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then !(s j) else s j

private lemma mean_pair (i : Fin n) (f g : (Fin n → Bool) → ℝ)
    (h : ∀ s, f s + f (flipBit i s) = g s + g s) :
    (𝔼 s, f s) = 𝔼 s, g s := by
  have hi : Function.Involutive (flipBit i) := by
    intro s
    funext j
    by_cases hj : j = i <;> simp [flipBit, hj]
  have he : (𝔼 s, f (flipBit i s)) = 𝔼 s, f s :=
    Fintype.expect_bijective (flipBit i) hi.bijective _ f (fun _ => rfl)
  have hh : (𝔼 s, (f s + f (flipBit i s))) = 𝔼 s, (g s + g s) :=
    Finset.expect_congr rfl (fun s _ => h s)
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, he] at hh
  linarith only [hh]

private def partialDot (x : Fin n → ℝ) (A : Finset (Fin n)) (s : Fin n → Bool) : ℝ :=
  ∑ j ∈ A, sign (s j) * x j

private lemma insert_pair (x : Fin n → ℝ) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) (s : Fin n → Bool) :
    partialDot x (insert i A) s = sign (s i) * x i + partialDot x A s ∧
    partialDot x (insert i A) (flipBit i s) = -sign (s i) * x i + partialDot x A s := by
  have hsign : sign (flipBit i s i) = -sign (s i) := by
    cases hb : s i <;> simp [flipBit, sign, hb]
  have ht : partialDot x A (flipBit i s) = partialDot x A s := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp [flipBit, hji]
  unfold partialDot at *
  rw [Finset.sum_insert hi, Finset.sum_insert hi, hsign, ht]
  exact ⟨rfl, rfl⟩

/-- Add one coordinate and average each pair of opposite choices for that coordinate. -/
private lemma partial_moments (x : Fin n → ℝ) (A : Finset (Fin n)) :
    (𝔼 s, (partialDot x A s)^2) = ∑ j ∈ A, (x j)^2 ∧
    (𝔼 s, (partialDot x A s)^4) ≤ 3 * (∑ j ∈ A, (x j)^2)^2 := by
  induction A using Finset.induction_on with
  | empty => simp [partialDot]
  | @insert i A hi ih =>
    obtain ⟨ih2, ih4⟩ := ih
    rw [Finset.sum_insert hi]
    constructor
    · have h : (𝔼 s, (partialDot x (insert i A) s)^2) =
          𝔼 s, ((x i)^2 + (partialDot x A s)^2) := by
        apply mean_pair i
        intro s
        obtain ⟨h₁, h₂⟩ := insert_pair x hi s
        rw [h₁, h₂]
        cases hb : s i <;> simp [sign] <;> ring
      rw [h, Finset.expect_add_distrib, Fintype.expect_const, ih2]
    · have h : (𝔼 s, (partialDot x (insert i A) s)^4) =
          𝔼 s, ((x i)^4 + 6 * (x i)^2 * (partialDot x A s)^2 + (partialDot x A s)^4) := by
        apply mean_pair i
        intro s
        obtain ⟨h₁, h₂⟩ := insert_pair x hi s
        rw [h₁, h₂]
        cases hb : s i <;> simp [sign] <;> ring
      rw [h, Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const,
        ← Finset.mul_expect, ih2]
      linear_combination ih4 + 2 * sq_nonneg ((x i)^2)

theorem dot_sq_mean (x : Fin n → ℝ) : (𝔼 s, (dot s x)^2) = ∑ j, (x j)^2 :=
  (partial_moments x Finset.univ).1

theorem dot_four_mean (x : Fin n → ℝ) :
    (𝔼 s, (dot s x)^4) ≤ 3 * (∑ j, (x j)^2)^2 :=
  (partial_moments x Finset.univ).2

private lemma abs_poly (t : ℝ) : 4 * t^2 ≤ t^4 + 4 * |t| := by
  have h : 4 * |t|^2 ≤ (|t|^2)^2 + 4 * |t| := by
    linear_combination sq_nonneg (|t|^2 - 2 * |t|) + 4 * mul_nonneg (abs_nonneg t) (sq_nonneg (|t| - 1))
  rw [sq_abs] at h
  linear_combination h

theorem dot_abs_lower (x : Fin n → ℝ) (hx : ∑ j, (x j)^2 = 1) :
    1 ≤ 4 * 𝔼 s, |dot s x| := by
  have h : (𝔼 s, 4 * (dot s x)^2) ≤ 𝔼 s, ((dot s x)^4 + 4 * |dot s x|) :=
    Finset.expect_le_expect (fun s _ => abs_poly (dot s x))
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, dot_sq_mean, hx] at h
  have h4 := dot_four_mean x
  rw [hx] at h4
  linarith only [h, h4]

theorem avg_corr_fourth_le (c : Fin n → Bool) :
    (𝔼 b : Fin n → Bool, (∑ k, sign (c k) * sign (b k))^4) ≤ 3 * (n : ℝ)^2 := by
  have hsign (v : Bool) : (sign v)^2 = 1 := by cases v <;> simp [sign]
  have h := dot_four_mean (fun k => sign (c k))
  simp only [hsign, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.expect_congr rfl
  intro b _
  unfold dot
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end Stable
