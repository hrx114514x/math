import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2500000

/-- For an actual rank-at-most-one operator, the sum of squared
norms on an orthonormal source basis equals the square of its
operator norm. This is the rank-one trace/norm identity used by
the occupied-direction bound in the source. -/
theorem rank_one_operator_basis_square_sum_eq_norm_square
    {E F I : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →L[ℂ] F) (b : OrthonormalBasis I ℂ E)
    (h : Module.finrank ℂ (LinearMap.range A.toLinearMap) ≤ 1) :
    (∑ i, ‖A (b i)‖^2) = ‖A‖^2 := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  letI : CompleteSpace F := FiniteDimensional.complete ℂ F
  let R := LinearMap.range A.toLinearMap
  by_cases hR : R = ⊥
  · have hz : A=0 := by
      apply ContinuousLinearMap.ext
      intro x
      have hx : A x ∈ R := ⟨x,rfl⟩
      rwa [hR,Submodule.mem_bot] at hx
    simp [hz]
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
  let e := ((‖y‖:ℝ):ℂ)⁻¹ • y
  have heR : e ∈ R := R.smul_mem _ hy
  have heN : ‖e‖=1 := by
    change ‖((‖y‖:ℝ):ℂ)⁻¹ • y‖=1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  have he0 : e ≠ 0 := by intro H; rw [H,norm_zero] at heN; exact zero_ne_one heN
  have hE : Submodule.span ℂ {e} ≤ R := (Submodule.span_singleton_le_iff_mem _ _).mpr heR
  have hdim : Module.finrank ℂ (Submodule.span ℂ {e}) = 1 := finrank_span_singleton he0
  have hEq : Submodule.span ℂ {e} = R :=
    Submodule.eq_of_le_of_finrank_eq hE (le_antisymm (Submodule.finrank_mono hE) (hdim ▸ h))
  let g : E →L[ℂ] ℂ := (InnerProductSpace.toDual ℂ F e).comp A
  have heInner : inner (𝕜 := ℂ) e e = 1 := by
    rw [inner_self_eq_norm_sq_to_K,heN]
    norm_num
  have hA : A = g.smulRight e := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : A x ∈ Submodule.span ℂ {e} := hEq.symm ▸ ⟨x,rfl⟩
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hx
    change A x = g x • e
    rw [← ht]
    change t • e = (InnerProductSpace.toDual ℂ F e (A x)) • e
    rw [InnerProductSpace.toDual_apply,← ht,inner_smul_right,heInner,mul_one]
  let u := (InnerProductSpace.toDual ℂ E).symm g
  have hu : InnerProductSpace.toDual ℂ E u = g := (InnerProductSpace.toDual ℂ E).apply_symm_apply _
  have hng : ‖g‖=‖u‖ := by rw [← hu]; exact (InnerProductSpace.toDual ℂ E).norm_map _
  have hnorm : ‖A‖=‖u‖ := by rw [hA,g.norm_smulRight_apply,heN,mul_one,hng]
  calc
    _ = ∑ i, ‖g (b i)‖^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hA]
      change ‖g (b j) • e‖^2 = _
      rw [norm_smul,heN,mul_one]
    _ = ∑ i, ‖inner (𝕜:=ℂ) (b i) u‖^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hu,InnerProductSpace.toDual_apply,norm_inner_symm]
    _ = ‖u‖^2 := b.sum_sq_norm_inner u
    _ = _ := by rw [hnorm]

#print axioms rank_one_operator_basis_square_sum_eq_norm_square
end PPTRank
