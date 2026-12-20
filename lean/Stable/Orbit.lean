import Mathlib

open MeasureTheory Filter
namespace Stable

/-! The geometric part of the obstruction on an arbitrary real L¹ space.
Only the two triangle equalities are needed to detect disjoint supports.
All representatives below are compared almost everywhere. -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem orbit_ae_triangle (u v : Lp ℝ 1 μ)
    (h : ‖u + v‖ = ‖u‖ + ‖v‖) :
    ∀ᵐ x ∂μ, |u x + v x| = |u x| + |v x| := by
  have hle : (fun x => ‖(u + v) x‖) ≤ᵐ[μ] (fun x => ‖u x‖ + ‖v x‖) := by
    filter_upwards [Lp.coeFn_add u v] with x hx
    rw [hx]
    exact norm_add_le _ _
  have hEq : (fun x => ‖(u + v) x‖) =ᵐ[μ] (fun x => ‖u x‖ + ‖v x‖) := by
    apply (integral_eq_iff_of_ae_le (L1.integrable_coeFn (u + v)).norm
      ((L1.integrable_coeFn u).norm.add (L1.integrable_coeFn v).norm) hle).mp
    change (∫ x, ‖(u + v) x‖ ∂μ) = ∫ x, ‖u x‖ + ‖v x‖ ∂μ
    rw [integral_add (L1.integrable_coeFn u).norm (L1.integrable_coeFn v).norm]
    simpa only [L1.norm_eq_integral_norm] using h
  filter_upwards [hEq, Lp.coeFn_add u v] with x hx hx'
  simpa only [hx', Pi.add_apply, Real.norm_eq_abs] using hx

private theorem orbit_ae_zero (u v : Lp ℝ 1 μ)
    (hp : ‖u + v‖ = ‖u‖ + ‖v‖) (hm : ‖u - v‖ = ‖u‖ + ‖v‖) :
    ∀ᵐ x ∂μ, u x = 0 ∨ v x = 0 := by
  have hm' : ‖u + -v‖ = ‖u‖ + ‖-v‖ := by simpa [sub_eq_add_neg] using hm
  filter_upwards [orbit_ae_triangle u v hp, orbit_ae_triangle u (-v) hm',
    Lp.coeFn_neg v] with x hx hy hv
  simp only [hv, Pi.neg_apply, abs_neg, ← sub_eq_add_neg] at hy
  have he : (u x + v x) ^ 2 = (u x - v x) ^ 2 := by
    rw [← sq_abs (u x + v x), ← sq_abs (u x - v x), hx, hy]
  apply mul_eq_zero.mp
  nlinarith only [he]

variable {I : Type*} [Fintype I]

private theorem orbit_row_norm (f : I → Lp ℝ 1 μ)
    (hf : ∀ a : I → ℝ, ‖∑ i, a i • f i‖ = (∑ i, |a i|) / Fintype.card I)
    (i : I) : ‖f i‖ = 1 / (Fintype.card I : ℝ) := by
  classical
  simpa [ite_smul, apply_ite abs] using hf (fun k => if k = i then 1 else 0)

private theorem orbit_pair_norm (f : I → Lp ℝ 1 μ)
    (hf : ∀ a : I → ℝ, ‖∑ i, a i • f i‖ = (∑ i, |a i|) / Fintype.card I)
    {i j : I} (hij : i ≠ j) (t : ℝ) :
    ‖f i + t • f j‖ = ‖f i‖ + |t| * ‖f j‖ := by
  classical
  have h := hf (fun k => (if k = i then 1 else 0) + (if k = j then t else 0))
  have ha (k : I) :
      |((if k = i then 1 else 0) + (if k = j then t else 0) : ℝ)| =
      (if k = i then 1 else 0) + (if k = j then |t| else 0) := by
    by_cases hki : k = i
    · subst k
      simp [hij]
    · simp [hki, apply_ite abs]
  simp only [ha, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib] at h
  rw [orbit_row_norm f hf i, orbit_row_norm f hf j]
  simpa [add_mul, div_eq_mul_inv] using h

private theorem orbit_active [Nonempty I] (f : I → Lp ℝ 1 μ)
    (hf : ∀ a : I → ℝ, ‖∑ i, a i • f i‖ = (∑ i, |a i|) / Fintype.card I) :
    ∀ᵐ x ∂μ, ∃ i, ∀ j, j ≠ i → f j x = 0 := by
  have hd : ∀ᵐ x ∂μ, ∀ i j, i ≠ j → f i x = 0 ∨ f j x = 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have hp : ‖f i + f j‖ = ‖f i‖ + ‖f j‖ := by
      simpa using orbit_pair_norm f hf hij 1
    have hm : ‖f i - f j‖ = ‖f i‖ + ‖f j‖ := by
      simpa [sub_eq_add_neg] using orbit_pair_norm f hf hij (-1)
    filter_upwards [orbit_ae_zero _ _ hp hm] with x hx using fun _ => hx
  filter_upwards [hd] with x hx
  by_cases hy : ∃ i, f i x ≠ 0
  · obtain ⟨i, hi⟩ := hy
    exact ⟨i, fun j hj => (hx j i hj).resolve_right hi⟩
  · push Not at hy
    exact ⟨Classical.arbitrary I, fun j _ => hy j⟩

private theorem orbit_ae_sum (f : I → Lp ℝ 1 μ) (a : I → ℝ) :
    ∀ᵐ x ∂μ, (∑ i, a i • f i) x = ∑ i, a i * f i x := by
  have h : ∀ᵐ x ∂μ, ∀ i, (a i • f i) x = a i * f i x :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (a i) (f i)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i • f i), h] with x hx hy
  exact hx.trans (Finset.sum_congr rfl fun i _ => hy i)

end

/-- Rowwise separation, weighted by the target row, forces at least one column
to be far apart after any linear isometry of the ambient real L¹ space.
The bounds on the weights match the application; the proof needs only `hsep`. -/
theorem orbit_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {I J K : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype K] [Nonempty K]
    (A : I → K → ℝ) (B : J → K → ℝ)
    (f : I → Lp ℝ 1 μ) (h : J → Lp ℝ 1 μ) (w : J → ℝ)
    (hf : ∀ a : I → ℝ, ‖∑ i, a i • f i‖ = (∑ i, |a i|) / Fintype.card I)
    (hh : ∀ a : J → ℝ, ‖∑ j, a j • h j‖ = (∑ j, |a j|) / Fintype.card J)
    (_hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (hsep : ∀ i j (a b : ℝ), (Fintype.card K : ℝ) * w j * |b| ≤
      ∑ k, |A i k * a - B j k * b|)
    (g : Lp ℝ 1 μ ≃ₗᵢ[ℝ] Lp ℝ 1 μ) :
    ∃ k, (∑ j, w j) / Fintype.card J ≤
      ‖g (∑ i, A i k • f i) - ∑ j, B j k • h j‖ := by
  classical
  let u : I → Lp ℝ 1 μ := fun i => g (f i)
  have hu : ∀ a : I → ℝ, ‖∑ i, a i • u i‖ = (∑ i, |a i|) / Fintype.card I := by
    intro a
    have he : g (∑ i, a i • f i) = ∑ i, a i • u i := by simp [map_sum, u]
    rw [← he, g.norm_map, hf]
  let d : K → Lp ℝ 1 μ := fun k => (∑ i, A i k • u i) - ∑ j, B j k • h j
  have hd : ∀ᵐ x ∂μ, ∀ k, d k x =
      (∑ i, A i k * u i x) - ∑ j, B j k * h j x := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [Lp.coeFn_sub (∑ i, A i k • u i) (∑ j, B j k • h j),
      orbit_ae_sum u (fun i => A i k), orbit_ae_sum h (fun j => B j k)] with x hx hi hj
    simpa only [d, Pi.sub_apply, hi, hj] using hx
  let P : J → Ω → ℝ := fun j x => (Fintype.card K : ℝ) * w j * ‖h j x‖
  let Q : K → Ω → ℝ := fun k x => ‖d k x‖
  have hle : (fun x => ∑ j, P j x) ≤ᵐ[μ] (fun x => ∑ k, Q k x) := by
    filter_upwards [orbit_active u hu, orbit_active h hh, hd] with x hi hj hx
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    have hp : ∑ l, P l x = P j x := by
      refine Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_
      intro l _ hl
      simp [P, hj l hl]
    have hq (k : K) : Q k x = |A i k * u i x - B j k * h j x| := by
      dsimp only [Q]
      rw [hx k, Real.norm_eq_abs]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        intro l _ hl
        rw [hj l hl, mul_zero]
      · intro l _ hl
        rw [hi l hl, mul_zero]
    rw [hp]
    simp only [P, Real.norm_eq_abs, hq]
    exact hsep i j (u i x) (h j x)
  have hP : ∀ j ∈ Finset.univ, Integrable (P j) μ :=
    fun j _ => (L1.integrable_coeFn (h j)).norm.const_mul _
  have hQ : ∀ k ∈ Finset.univ, Integrable (Q k) μ :=
    fun k _ => (L1.integrable_coeFn (d k)).norm
  have hsum := integral_mono_ae (integrable_finsetSum _ hP) (integrable_finsetSum _ hQ) hle
  rw [integral_finsetSum _ hP, integral_finsetSum _ hQ] at hsum
  simp only [P, Q, integral_const_mul, ← L1.norm_eq_integral_norm, orbit_row_norm h hh] at hsum
  have htotal : (Fintype.card K : ℝ) * ((∑ j, w j) / Fintype.card J) ≤ ∑ k, ‖d k‖ := by
    refine le_trans (le_of_eq ?_) hsum
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcol : ∃ k, (∑ j, w j) / Fintype.card J ≤ ‖d k‖ := by
    by_contra! hlt
    have hs : (∑ k, ‖d k‖) < ∑ _k : K, (∑ j, w j) / Fintype.card J :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hlt k)
    exact (not_lt_of_ge htotal) (by simpa using hs)
  obtain ⟨k, hk⟩ := hcol
  exact ⟨k, by simpa [map_sum, d, u] using hk⟩

end Stable
