import Mathlib

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Stable

/-- Equal-length interval indicators realize the normalized finite `ℓ¹` norm. -/
theorem exists_atoms (I : Type) [Fintype I] [Nonempty I] :
    ∃ f : I → Lp ℝ 1 (volume : Measure (Set.Icc (0 : ℝ) 1)),
      ∀ a : I → ℝ, ‖∑ i, a i • f i‖ = (∑ i, |a i|) / (Fintype.card I : ℝ) := by
  classical
  let X := Set.Icc (0 : ℝ) 1
  let μ : Measure X := volume
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast Fintype.card_pos (α := I)
  let e := Fintype.equivFin I
  let endpoint (k : ℕ) (hk : k ≤ Fintype.card I) : X :=
    ⟨(k : ℝ) / n, div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_le_iff₀ hn).2 (by simpa only [one_mul] using
        (show (k : ℝ) ≤ (Fintype.card I : ℝ) by exact_mod_cast hk))⟩
  let left (i : I) : X := endpoint (e i).val (e i).isLt.le
  let right (i : I) : X := endpoint ((e i).val + 1) (Nat.succ_le_of_lt (e i).isLt)
  let S (i : I) : Set X := Ioc (left i) (right i)
  have hmeas (i : I) : MeasurableSet (S i) := measurableSet_Ioc
  have hfin (i : I) : μ (S i) ≠ ∞ := measure_ne_top μ (S i)
  have hordered {i j : I} (hij : (e i).val < (e j).val) : Disjoint (S i) (S j) := by
    apply Set.Ioc_disjoint_Ioc_of_le
    change (↑((e i).val + 1) : ℝ) / n ≤ ((e j).val : ℝ) / n
    apply div_le_div_of_nonneg_right _ hn.le
    exact_mod_cast Nat.succ_le_of_lt hij
  have hdisj {i j : I} (hij : i ≠ j) : Disjoint (S i) (S j) := by
    have hidx : (e i).val ≠ (e j).val := fun h => hij (e.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hidx with h | h
    · exact hordered h
    · exact (hordered h).symm
  have hmeasure (i : I) : μ.real (S i) = 1 / n := by
    change (volume (Ioc (left i) (right i))).toReal = _
    rw [unitInterval.volume_Ioc]
    change (ENNReal.ofReal ((↑((e i).val + 1) : ℝ) / n - ((e i).val : ℝ) / n)).toReal = _
    rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    exact ENNReal.toReal_ofReal (div_nonneg zero_le_one hn.le)
  let f (i : I) : Lp ℝ 1 μ := indicatorConstLp 1 (hmeas i) (hfin i) 1
  let q (a : I → ℝ) (i : I) : X → ℝ := (S i).indicator (fun _ => a i)
  refine ⟨f, fun a => ?_⟩
  have hpoint (x : X) : |∑ i, q a i x| = ∑ i, q (fun j => |a j|) i x := by
    by_cases hx : ∃ i, x ∈ S i
    · obtain ⟨i, hi⟩ := hx
      have hsum (c : I → ℝ) : (∑ j, q c j x) = c i := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · exact Set.indicator_of_mem hi _
        · intro j _ hji
          exact Set.indicator_of_notMem
            (fun hj => Set.disjoint_left.1 (hdisj hji) hj hi) _
      rw [hsum a, hsum (fun j => |a j|)]
    · have hzero (i : I) : x ∉ S i := fun hi => hx ⟨i, hi⟩
      simp [q, Set.indicator_of_notMem, hzero]
  have hf : ∀ᵐ x ∂μ, ∀ i, f i x = q (fun _ => 1) i x :=
    ae_all_iff.2 fun i => indicatorConstLp_coeFn
  have hsmul : ∀ᵐ x ∂μ, ∀ i, (a i • f i) x = a i * f i x :=
    ae_all_iff.2 fun i => by
      filter_upwards [Lp.coeFn_smul (a i) (f i)] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hsum : ∀ᵐ x ∂μ,
      (∑ i, a i • f i) x = ∑ i, q a i x := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i • f i), hf, hsmul]
      with x hx hfx hsx
    rw [hx]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsx i, hfx i]
    by_cases hi : x ∈ S i <;> simp [q, hi]
  rw [L1.norm_eq_integral_norm]
  calc
    (∫ x, ‖(∑ i, a i • f i) x‖ ∂μ) =
        ∫ x, ∑ i, q (fun j => |a j|) i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsum] with x hx
      rw [hx, Real.norm_eq_abs, hpoint]
    _ = ∑ i, ∫ x, q (fun j => |a j|) i x ∂μ := by
      apply integral_finsetSum
      intro i _
      exact (integrable_const |a i|).indicator (hmeas i)
    _ = (∑ i, |a i|) / n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [show q (fun j => |a j|) i = (S i).indicator (fun _ => |a i|) from rfl,
        integral_indicator_const _ (hmeas i), hmeasure, smul_eq_mul]
      ring

end Stable
