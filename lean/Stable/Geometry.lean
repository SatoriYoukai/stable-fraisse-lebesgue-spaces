import Stable.Moment

open scoped BigOperators

noncomputable section

namespace Stable

private def correlation {n : ℕ} (s b : Fin n → Bool) : ℝ :=
  ∑ k, sign (s k) * sign (b k)

private theorem sign_distance_identity (u v : Bool) (a t : ℝ) :
    2 * |sign u * a - sign v * t| =
      (1 + sign u * sign v) * |a - t| + (1 - sign u * sign v) * |a + t| := by
  have hs : sign u * sign u = 1 := by
    cases u <;> norm_num [sign]
  have hsa : |sign u| = 1 := by
    cases u <;> norm_num [sign]
  have hfactor :
      sign u * (sign u * a - sign v * t) = a - sign u * sign v * t := by
    calc
      _ = (sign u * sign u) * a - (sign u * sign v) * t := by ring
      _ = _ := by rw [hs, one_mul]
  have habs :
      |sign u * a - sign v * t| = |a - sign u * sign v * t| := by
    calc
      _ = |sign u * (sign u * a - sign v * t)| := by rw [abs_mul, hsa, one_mul]
      _ = _ := by rw [hfactor]
  rw [habs]
  cases u <;> cases v <;> norm_num [sign, sub_neg_eq_add]

/-- A small correlation forces a distance from the entire line spanned by the sample. -/
private theorem distance_le_of_small_correlation {n : ℕ} (s b : Fin n → Bool)
    (hc : |correlation s b| ≤ (n : ℝ) / 2) (a t : ℝ) :
    (n : ℝ) / 2 * |t| ≤ ∑ k, |sign (s k) * a - sign (b k) * t| := by
  have heq :
      2 * (∑ k, |sign (s k) * a - sign (b k) * t|) =
        ((n : ℝ) + correlation s b) * |a - t| +
          ((n : ℝ) - correlation s b) * |a + t| := by
    rw [Finset.mul_sum]
    simp_rw [sign_distance_identity]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, correlation]
  have hplus : (n : ℝ) / 2 ≤ (n : ℝ) + correlation s b := by
    have hc' := (abs_le.mp hc).1
    linarith
  have hminus : (n : ℝ) / 2 ≤ (n : ℝ) - correlation s b := by
    have hc' := (abs_le.mp hc).2
    linarith
  have htriangle : 2 * |t| ≤ |a - t| + |a + t| := by
    have h := abs_add_le (t - a) (a + t)
    rw [show t - a + (a + t) = 2 * t by ring, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num, abs_sub_comm t a] at h
    exact h
  have htwice : (n : ℝ) * |t| ≤ 2 * (∑ k, |sign (s k) * a - sign (b k) * t|) :=
    calc
      _ = ((n : ℝ) / 2) * (2 * |t|) := by ring
      _ ≤ ((n : ℝ) / 2) * (|a - t| + |a + t|) :=
        mul_le_mul_of_nonneg_left htriangle (by positivity)
      _ = ((n : ℝ) / 2) * |a - t| + ((n : ℝ) / 2) * |a + t| := by ring
      _ ≤ ((n : ℝ) + correlation s b) * |a - t| +
          ((n : ℝ) - correlation s b) * |a + t| :=
        add_le_add (mul_le_mul_of_nonneg_right hplus (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hminus (abs_nonneg _))
      _ = _ := heq.symm
  nlinarith only [htwice]

/-- At least half of the sign vectors are separated from all the sample lines by a fixed fraction
of their length. The weight is one half on those vectors and zero elsewhere. -/
theorem exists_distance_weight {n N : ℕ} (hn : 0 < n)
    (s : Fin N → Fin n → Bool) (hs : 96 * N ≤ n ^ 2) :
    ∃ w : (Fin n → Bool) → ℝ, (∀ b, 0 ≤ w b ∧ w b ≤ 1) ∧
      (1 / 4 ≤ 𝔼 b, w b) ∧
      ∀ i b (a t : ℝ), (n : ℝ) * w b * |t| ≤
        ∑ k, |sign (s i k) * a - sign (b k) * t| := by
  classical
  let m : ℝ := (n : ℝ) / 2
  let q : ℝ := m ^ 4
  let w (b : Fin n → Bool) : ℝ :=
    if ∀ i : Fin N, |correlation (s i) b| ≤ m then 1 / 2 else 0
  have hq : 0 < q := by
    dsimp [q, m]
    positivity
  refine ⟨w, ?_, ?_, ?_⟩
  · intro b
    dsimp [w]
    split_ifs <;> norm_num
  · have hpoint (b : Fin n → Bool) :
        q ≤ 2 * q * w b + ∑ i, (correlation (s i) b) ^ 4 := by
      by_cases hb : ∀ i : Fin N, |correlation (s i) b| ≤ m
      · rw [show w b = 1 / 2 from if_pos hb]
        have hnonneg : 0 ≤ ∑ i, (correlation (s i) b) ^ 4 :=
          Finset.sum_nonneg fun i _ => by positivity
        nlinarith only [hnonneg]
      · rw [show w b = 0 from if_neg hb, mul_zero, zero_add]
        obtain ⟨i, hi⟩ := not_forall.mp hb
        have hterm : q ≤ (correlation (s i) b) ^ 4 := by
          calc
            q ≤ |correlation (s i) b| ^ 4 :=
              pow_le_pow_left₀ (by dsimp [m]; positivity) (not_le.mp hi).le 4
            _ = _ := (show Even (4 : ℕ) from ⟨2, by decide⟩).pow_abs _
        exact hterm.trans
          (Finset.single_le_sum (f := fun j : Fin N => (correlation (s j) b) ^ 4)
            (fun j _ => by positivity) (Finset.mem_univ i))
    have havg :
        q ≤ (2 * q) * (𝔼 b, w b) + ∑ i, 𝔼 b, (correlation (s i) b) ^ 4 := by
      calc
        q = (𝔼 _b : Fin n → Bool, q) := (Fintype.expect_const q).symm
        _ ≤ (𝔼 b, (2 * q * w b + ∑ i, (correlation (s i) b) ^ 4)) :=
          Finset.expect_le_expect fun b _ => hpoint b
        _ = _ := by rw [Finset.expect_add_distrib, Finset.mul_expect, Finset.expect_sum_comm]
    have hsum :
        (∑ i, 𝔼 b, (correlation (s i) b) ^ 4) ≤ (N : ℝ) * (3 * (n : ℝ)^2) := by
      calc
        _ ≤ ∑ _i : Fin N, 3 * (n : ℝ)^2 :=
          Finset.sum_le_sum fun i _ => avg_corr_fourth_le (s i)
        _ = _ := by simp
    have hsize : 96 * (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hs
    have hbudget : (N : ℝ) * (3 * (n : ℝ)^2) ≤ q / 2 := by
      have hprod := mul_le_mul_of_nonneg_right hsize (sq_nonneg (n : ℝ))
      dsimp [q, m]
      nlinarith only [hprod]
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * q by positivity)).mp
    linarith only [havg, hsum.trans hbudget]
  · intro i b a t
    by_cases hb : ∀ j : Fin N, |correlation (s j) b| ≤ m
    · rw [show w b = 1 / 2 from if_pos hb]
      convert distance_le_of_small_correlation (s i) b (hb i) a t using 1
      ring
    · rw [show w b = 0 from if_neg hb, mul_zero, zero_mul]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _

end Stable
