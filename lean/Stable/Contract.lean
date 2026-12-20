import Stable.Moment

/-! Rademacher contraction for finite sign samples.
We work with an arbitrary choice of vector for each sign sequence. -/

noncomputable section
namespace Stable

open Finset
open scoped BigOperators

namespace Contraction

variable {N n : ℕ}

private def toggle (i : Fin N) (σ : Fin N → Bool) (j : Fin N) : Bool :=
  if j = i then !(σ j) else σ j

private lemma toggle_twice (i : Fin N) (σ : Fin N → Bool) :
    toggle i (toggle i σ) = σ := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

private lemma toggle_sign (i : Fin N) (σ : Fin N → Bool) :
    sign (toggle i σ i) = -sign (σ i) := by
  cases h : σ i <;> simp [toggle, h, sign]

private lemma toggle_expect (i : Fin N) (f : (Fin N → Bool) → ℝ) :
    (𝔼 σ, f (toggle i σ)) = 𝔼 σ, f σ :=
  Fintype.expect_equiv
    (⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩ :
      (Fin N → Bool) ≃ (Fin N → Bool))
    _ f (fun _ => rfl)

private lemma pair_le (i : Fin N) (f g : (Fin N → Bool) → ℝ)
    (h : ∀ σ, f σ + f (toggle i σ) ≤ g σ + g (toggle i σ)) :
    (𝔼 σ, f σ) ≤ 𝔼 σ, g σ := by
  have H : (𝔼 σ, (f σ + f (toggle i σ))) ≤ 𝔼 σ, (g σ + g (toggle i σ)) :=
    expect_le_expect (fun σ _ => h σ)
  rw [expect_add_distrib, expect_add_distrib, toggle_expect, toggle_expect] at H
  linarith

private lemma choice_le (b : Bool) (u v : ℝ) :
    sign b * |u| + -sign b * |v| ≤ sign b * u + -sign b * v ∨
    sign b * |u| + -sign b * |v| ≤ sign b * v + -sign b * u := by
  have h := abs_le.mp (abs_abs_sub_abs_le_abs_sub u v)
  rcases le_total v u with h' | h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
    cases b
    · right
      simp [sign]
      linarith [h.1]
    · left
      simp [sign]
      linarith [h.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
    cases b
    · left
      simp [sign]
      linarith [h.1]
    · right
      simp [sign]
      linarith [h.2]

/-- The rows in t have absolute values, the other rows are linear. -/
private def score (s : Fin N → Fin n → Bool) (t : Finset (Fin N))
    (σ : Fin N → Bool) (x : Ball n) : ℝ :=
  ∑ i, sign (σ i) * (if i ∈ t then |dot (s i) x.val| else dot (s i) x.val)

private lemma score_pair (s : Fin N → Fin n → Bool) (t : Finset (Fin N))
    (i : Fin N) (hi : i ∉ t) (σ : Fin N → Bool) (x y : Ball n) :
    score s (insert i t) σ x + score s (insert i t) (toggle i σ) y ≤
      score s t σ x + score s t (toggle i σ) y ∨
    score s (insert i t) σ x + score s (insert i t) (toggle i σ) y ≤
      score s t σ y + score s t (toggle i σ) x := by
  unfold score
  simp only [← sum_add_distrib]
  rcases choice_le (σ i) (dot (s i) x.val) (dot (s i) y.val) with h | h
  · left
    apply sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j
      simpa [hi, toggle_sign] using h
    · simp [hj]
  · right
    apply sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j
      simpa [hi, toggle_sign] using h
    · simp [hj, toggle, add_comm]

/-- For each sign sequence take the better of the original two vectors for the
less contracted score. This dominates both possible pairings simultaneously. -/
private lemma remove_abs (s : Fin N → Fin n → Bool) (t : Finset (Fin N))
    (i : Fin N) (hi : i ∉ t) (y : (Fin N → Bool) → Ball n) :
    ∃ z : (Fin N → Bool) → Ball n,
      (𝔼 σ, score s (insert i t) σ (y σ)) ≤ 𝔼 σ, score s t σ (z σ) := by
  let z := fun σ => if score s t σ (y σ) ≤ score s t σ (y (toggle i σ))
    then y (toggle i σ) else y σ
  have h (σ : Fin N → Bool) :
      score s t σ (y σ) ≤ score s t σ (z σ) ∧
      score s t σ (y (toggle i σ)) ≤ score s t σ (z σ) := by
    dsimp only [z]
    split
    · exact ⟨by assumption, le_rfl⟩
    · exact ⟨le_rfl, le_of_not_ge (by assumption)⟩
  refine ⟨z, pair_le i _ _ ?_⟩
  intro σ
  have h' := h (toggle i σ)
  rw [toggle_twice] at h'
  rcases score_pair s t i hi σ (y σ) (y (toggle i σ)) with H | H
  · exact H.trans (add_le_add (h σ).1 h'.1)
  · exact H.trans (add_le_add (h σ).2 h'.2)

private lemma linear_score_sq (s : Fin N → Fin n → Bool) (σ : Fin N → Bool)
    (x : Ball n) :
    (score s ∅ σ x)^2 ≤ ∑ j, (dot σ (fun i => sign (s i j)))^2 := by
  have heq : score s ∅ σ x = ∑ j, dot σ (fun i => sign (s i j)) * x.val j := by
    simp only [score, notMem_empty, if_false, dot, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  rw [heq]
  exact (sum_mul_sq_le_sq_mul_sq univ _ _).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) x.property)

private lemma linear_mean (s : Fin N → Fin n → Bool) (y : (Fin N → Bool) → Ball n) :
    (𝔼 σ, score s ∅ σ (y σ)) ≤ Real.sqrt ((N : ℝ) * n) := by
  have hsign (b : Bool) : (sign b)^2 = 1 := by cases b <;> simp [sign]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ 𝔼 σ, (score s ∅ σ (y σ))^2 := by
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ (fun σ => score s ∅ σ (y σ)) (fun _ => (1 : ℝ))
    _ ≤ 𝔼 σ, ∑ j, (dot σ (fun i => sign (s i j)))^2 :=
      expect_le_expect fun σ _ => linear_score_sq s σ (y σ)
    _ = _ := by
      rw [expect_sum_comm]
      simp only [dot_sq_mean, hsign, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact mul_comm _ _

private lemma mixed_mean (s : Fin N → Fin n → Bool) (t : Finset (Fin N))
    (y : (Fin N → Bool) → Ball n) :
    (𝔼 σ, score s t σ (y σ)) ≤ Real.sqrt ((N : ℝ) * n) := by
  induction t using Finset.induction_on generalizing y with
  | empty => exact linear_mean s y
  | @insert i t hi ih =>
    obtain ⟨z, hz⟩ := remove_abs s t i hi y
    exact hz.trans (ih z)

end Contraction

/-- The vector may depend arbitrarily on all the signs. -/
theorem contract {N n : ℕ} (s : Fin N → Fin n → Bool) (y : (Fin N → Bool) → Ball n) :
    (𝔼 σ : Fin N → Bool, ∑ i, sign (σ i) * |dot (s i) (y σ).val|) ≤
      Real.sqrt ((N : ℝ) * n) := by
  simpa only [Contraction.score, mem_univ, if_true] using Contraction.mixed_mean s univ y

end Stable
