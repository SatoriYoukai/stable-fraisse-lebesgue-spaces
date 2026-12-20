import Stable.Atoms
import Stable.Geometry
import Stable.Orbit
import Stable.Sample

/-!
# Failure of stable Fraïssé homogeneity on real L¹[0,1]

The domain is a subspace of the very same L¹ in which both embeddings take values.
The operator norm is tested on the columns of the full Boolean cube.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace Stable

/-- Real L¹ for Lebesgue measure on the closed unit interval. -/
abbrev X := Lp ℝ 1 (volume : Measure (Set.Icc (0 : ℝ) 1))

/-- A linear embedding with the prescribed two-sided estimates. -/
def Near {E : Submodule ℝ X} (δ : ℝ) (T : E →L[ℝ] X) : Prop :=
  ∀ x : E, (1 + δ)⁻¹ * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + δ) * ‖x‖

/-- In the stable property the choice of δ precedes the choice of the subspace. -/
def StableFraisseL1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ E : Submodule ℝ X, FiniteDimensional ℝ E →
    ∀ T U : E →L[ℝ] X, Near δ T → Near δ U →
    ∃ g : X ≃ₗᵢ[ℝ] X, ‖g.toLinearIsometry.toContinuousLinearMap.comp T - U‖ ≤ ε

/-- Descend A to the range of B. The upper norm estimate gives the required
kernel inclusion. A unit vector witnessing separation gives an operator norm bound. -/
private theorem of_maps {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (A B : (Fin n → ℝ) →ₗ[ℝ] X)
    (h : ∀ x, (1 + δ)⁻¹ * ‖B x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ (1 + δ) * ‖B x‖)
    (sep : ∀ g : X ≃ₗᵢ[ℝ] X, ∃ x, ‖B x‖ = 1 ∧ 1 / 4 ≤ ‖g (A x) - B x‖) :
    ∃ E : Submodule ℝ X, FiniteDimensional ℝ E ∧
      ∃ T U : E →L[ℝ] X, Near δ T ∧ Near δ U ∧
        ∀ g : X ≃ₗᵢ[ℝ] X, (1 : ℝ) / 8 < ‖g.toLinearIsometry.toContinuousLinearMap.comp T - U‖ := by
  have hker : B.ker ≤ A.ker := by
    intro x hx
    have hu := (h x).2
    rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at hu
    exact LinearMap.mem_ker.mpr (norm_eq_zero.mp (le_antisymm hu (norm_nonneg _)))
  let T : B.range →L[ℝ] X :=
    LinearMap.toContinuousLinearMap ((B.ker.liftQ A hker).comp B.quotKerEquivRange.symm.toLinearMap)
  have hT (x : Fin n → ℝ) : T (B.rangeRestrict x) = A x :=
    congrArg (B.ker.liftQ A hker) (B.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩)
  refine ⟨B.range, inferInstance, T, B.range.subtypeL, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := B.surjective_rangeRestrict y
    rw [hT]
    exact h x
  · intro y
    change (1 + δ)⁻¹ * ‖y‖ ≤ ‖y‖ ∧ ‖y‖ ≤ (1 + δ) * ‖y‖
    have hy : ‖y‖ ≤ (1 + δ) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    exact ⟨(inv_mul_le_iff₀ (by positivity : 0 < 1 + δ)).mpr hy, hy⟩
  · intro g
    obtain ⟨x, hx, hd⟩ := sep g
    have hu := (g.toLinearIsometry.toContinuousLinearMap.comp T - B.range.subtypeL).le_opNorm
      (B.rangeRestrict x)
    change ‖g (T (B.rangeRestrict x)) - B x‖ ≤ _ * ‖B x‖ at hu
    rw [hT, hx, mul_one] at hu
    exact (show (1 : ℝ) / 8 < 1 / 4 by norm_num).trans_le (hd.trans hu)

private def cubeMap {I : Type} [Fintype I] {n : ℕ} (s : I → Fin n → Bool) (f : I → X) :
    (Fin n → ℝ) →ₗ[ℝ] X where
  toFun x := ∑ i, dot (s i) x • f i
  map_add' x y := by
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : dot (s i) (c • x) = c * dot (s i) x := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [hd]

private lemma cubeMap_norm {I : Type} [Fintype I] {n : ℕ} (s : I → Fin n → Bool) (f : I → X)
    (hf : ∀ a : I → ℝ, ‖∑ i, a i • f i‖ = (∑ i, |a i|) / Fintype.card I)
    (x : Fin n → ℝ) :
    ‖cubeMap s f x‖ = 𝔼 i, |dot (s i) x| := by
  rw [Fintype.expect_eq_sum_div_card]
  exact hf (fun i => dot (s i) x)

private def axis {n : ℕ} (k : Fin n) : Fin n → ℝ := fun j => if j = k then 1 else 0

private lemma dot_axis {n : ℕ} (b : Fin n → Bool) (k : Fin n) :
    dot b (axis k) = sign (b k) := by
  simp [dot, axis, mul_ite]

private lemma cubeMap_axis {I : Type} [Fintype I] {n : ℕ}
    (s : I → Fin n → Bool) (f : I → X) (k : Fin n) :
    cubeMap s f (axis k) = ∑ i, sign (s i k) • f i := by
  change (∑ i, dot (s i) (axis k) • f i) = _
  simp only [dot_axis]

/-- One fixed ε = 1/8 works against every positive distortion parameter. -/
theorem counterexample_L1 (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Submodule ℝ X, FiniteDimensional ℝ E ∧
      ∃ T U : E →L[ℝ] X, Near δ T ∧ Near δ U ∧
        ∀ g : X ≃ₗᵢ[ℝ] X, (1 : ℝ) / 8 < ‖g.toLinearIsometry.toContinuousLinearMap.comp T - U‖ := by
  obtain ⟨n, N, hn, hN, hsize, s, hs⟩ := exists_sample hδ
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨f, hf⟩ := exists_atoms (Fin N)
  obtain ⟨h, hh⟩ := exists_atoms (Fin n → Bool)
  obtain ⟨w, hw, hmean, hsep⟩ := exists_distance_weight hn s hsize
  refine of_maps hδ (cubeMap s f) (cubeMap (fun b => b) h) ?_ ?_
  · intro x
    rw [cubeMap_norm s f hf, cubeMap_norm _ h hh]
    exact hs x
  · intro g
    obtain ⟨k, hk⟩ := orbit_bound (fun i k => sign (s i k))
      (fun (b : Fin n → Bool) k => sign (b k)) f h w hf hh hw
      (by simpa only [Fintype.card_fin] using hsep) g
    refine ⟨axis k, ?_, ?_⟩
    · have habs (t : Bool) : |sign t| = 1 := by cases t <;> simp [sign]
      rw [cubeMap_norm _ h hh]
      simp only [dot_axis, habs, Fintype.expect_const]
    · rw [cubeMap_axis, cubeMap_axis]
      rw [Fintype.expect_eq_sum_div_card] at hmean
      exact hmean.trans hk

/-- The real L¹ space on the Lebesgue unit interval is not stable Fraïssé. -/
theorem not_stable_L1 : ¬ StableFraisseL1 := by
  intro h
  obtain ⟨δ, hδ, hp⟩ := h (1 / 8) (by norm_num)
  obtain ⟨E, hE, T, U, hT, hU, hsep⟩ := counterexample_L1 δ hδ
  obtain ⟨g, hg⟩ := hp E hE T U hT hU
  exact (hsep g).not_ge hg

end Stable
