import Stable.Moment
import Stable.Symm
import Stable.Contract

/-! Uniform multiplicative approximation of the Rademacher norm by a short sample. -/

noncomputable section
namespace Stable
open scoped BigOperators

private lemma sample_relative {a b B N δ : ℝ} (hδ : 0 < δ) (hN : 0 < N)
    (hsize : 16 * (1 + δ) * B ≤ δ * N)
    (hb : 1 ≤ 4 * b) (h : |N * a - N * b| ≤ 4 * B) :
    (1 + δ)⁻¹ * b ≤ a ∧ a ≤ (1 + δ) * b := by
  have hd : 0 < 1 + δ := by positivity
  have he : (1 + δ) * |N * a - N * b| ≤ δ * N * b := by
    linarith only [mul_le_mul_of_nonneg_left h hd.le, hsize,
      mul_le_mul_of_nonneg_left hb (mul_pos hδ hN).le]
  constructor
  · apply (inv_mul_le_iff₀ hd).mpr
    apply (mul_le_mul_iff_right₀ hN).mp
    linarith only [he, mul_le_mul_of_nonneg_left (neg_le_abs (N * a - N * b)) hd.le]
  · apply (mul_le_mul_iff_right₀ hN).mp
    linarith only [he, le_abs_self (N * a - N * b), mul_nonneg hδ.le (abs_nonneg (N * a - N * b))]

private lemma sample_dimensions {δ : ℝ} (hδ : 0 < δ) :
    ∃ n N : ℕ, 0 < n ∧ 0 < N ∧ 96 * N ≤ n ^ 2 ∧
      16 * (1 + δ) * Real.sqrt ((N : ℝ) * n) ≤ δ * N := by
  obtain ⟨q, hq⟩ := exists_nat_gt (16 * (1 + δ) / δ)
  have hqpos : 0 < (q : ℝ) := lt_trans (by positivity) hq
  have hqnat : 0 < q := by exact_mod_cast hqpos
  let n := 96 * q ^ 2
  let N := q ^ 2 * n
  have hn : 0 < n := by unfold n; positivity
  have hN : 0 < N := by unfold N; positivity
  refine ⟨n, N, hn, hN, ?_, ?_⟩
  · apply le_of_eq
    dsimp only [N, n]
    ring
  · have hcast : (N : ℝ) = (q : ℝ) ^ 2 * n := by simp only [N, Nat.cast_mul, Nat.cast_pow]
    rw [hcast, show (q : ℝ) ^ 2 * n * n = ((q : ℝ) * n) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hq).le
      (show 0 ≤ (q : ℝ) * n by positivity)]

/-- A single sample works for all real coefficient vectors, with room for the
fourth-moment obstruction in the bound on its cardinality. -/
theorem exists_sample {δ : ℝ} (hδ : 0 < δ) :
    ∃ n N : ℕ, 0 < n ∧ 0 < N ∧ 96 * N ≤ n ^ 2 ∧
      ∃ s : Fin N → Fin n → Bool, ∀ x : Fin n → ℝ,
        (1 + δ)⁻¹ * (𝔼 b, |dot b x|) ≤ (𝔼 i, |dot (s i) x|) ∧
        (𝔼 i, |dot (s i) x|) ≤ (1 + δ) * (𝔼 b, |dot b x|) := by
  obtain ⟨n, N, hn, hN, hcard, hsize⟩ := sample_dimensions hδ
  obtain ⟨s, hs⟩ := symmetrize (I := Fin N)
    (fun (b : Fin n → Bool) (x : Ball n) => |dot b x.val|)
    ⟨fun _ => 0, by simp⟩ (by intro b; simp [dot])
    (Real.sqrt ((N : ℝ) * n)) (fun t y => contract t y)
  refine ⟨n, N, hn, hN, hcard, s, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, dot]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hxpos : 0 < ∑ i, (x i)^2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg (x i))
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  let d := Real.sqrt (∑ i, (x i)^2)
  have hd : 0 < d := Real.sqrt_pos.mpr hxpos
  let y : Fin n → ℝ := fun i => x i / d
  have hy : ∑ i, (y i)^2 = 1 := by
    simp only [y, div_pow, ← Finset.sum_div]
    rw [show d^2 = ∑ i, (x i)^2 from Real.sq_sqrt hxpos.le, div_self hxpos.ne']
  have herr : |(N : ℝ) * (𝔼 i, |dot (s i) y|) - (N : ℝ) * (𝔼 b, |dot b y|)| ≤
      4 * Real.sqrt ((N : ℝ) * n) := by
    have he := Fintype.card_mul_expect (fun i => |dot (s i) y|)
    rw [Fintype.card_fin] at he
    rw [he]
    simpa only [Fintype.card_fin] using hs ⟨y, hy.le⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hl, hu⟩ := sample_relative hδ hNr hsize (dot_abs_lower y hy) herr
  have hscale (b : Fin n → Bool) : |dot b x| = d * |dot b y| := by
    rw [← abs_of_pos hd, ← abs_mul]
    congr 1
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [y]
    field_simp
  simp only [hscale, ← Finset.mul_expect]
  rw [mul_left_comm ((1 + δ)⁻¹) d, mul_left_comm (1 + δ) d]
  exact ⟨mul_le_mul_of_nonneg_left hl hd.le, mul_le_mul_of_nonneg_left hu hd.le⟩

end Stable
