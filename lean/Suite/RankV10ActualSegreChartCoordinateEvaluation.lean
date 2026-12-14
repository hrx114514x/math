import Suite.RankV10ActualSegreAffineSectionPolynomial
import Suite.RankV10ActualProjectivePuncturedChartEquiv
namespace PPTRank
open scoped BigOperators

/-- Actual first vector at affine chart coordinates, with the chosen
pivot coordinate normalized to 1. -/
noncomputable def actualSegreChartFirstVector
    {I J A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [Module ℂ A]
    (a : Basis I ℂ A) (i : I) (j : J) (z : SegrePuncturedChartVariables i j→ℂ) : A :=
  ∑ k,(MvPolynomial.eval z (segreChartFirstPolynomial i j k)) • a k

/-- Actual second vector at affine chart coordinates. -/
noncomputable def actualSegreChartSecondVector
    {I J B : Type*} [Fintype J] [DecidableEq J] [AddCommGroup B] [Module ℂ B]
    (b : Basis J ℂ B) (i : I) (j : J) (z : SegrePuncturedChartVariables i j→ℂ) : B :=
  ∑ k,(MvPolynomial.eval z (segreChartSecondPolynomial i j k)) • b k

theorem actual_segre_chart_first_vector_normalized
    {I J A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [Module ℂ A]
    (a : Basis I ℂ A) (i : I) (j : J) (z : SegrePuncturedChartVariables i j→ℂ) :
    a.coord i (actualSegreChartFirstVector a i j z)=1 := by
  classical
  simp only [actualSegreChartFirstVector,map_sum,map_smul,smul_eq_mul,Basis.coord_apply,
    Basis.repr_self_apply]
  rw [Finset.sum_eq_single i]
  · simp [segreChartFirstPolynomial]
  · intro k _ hk
    simp [hk,Ne.symm hk]
  · simp

theorem actual_segre_chart_second_vector_normalized
    {I J B : Type*} [Fintype J] [DecidableEq J] [AddCommGroup B] [Module ℂ B]
    (b : Basis J ℂ B) (i : I) (j : J) (z : SegrePuncturedChartVariables i j→ℂ) :
    b.coord j (actualSegreChartSecondVector b i j z)=1 := by
  classical
  simp only [actualSegreChartSecondVector,map_sum,map_smul,smul_eq_mul,Basis.coord_apply,
    Basis.repr_self_apply]
  rw [Finset.sum_eq_single j]
  · simp [segreChartSecondPolynomial]
  · intro k _ hk
    simp [hk,Ne.symm hk]
  · simp

/-- Evaluation of the literal chart polynomial gives the original
bilinear section at the actual normalized chart vectors. -/
theorem actual_segre_affine_bilinear_polynomial_evaluates_source
    {I J A B E : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup E] [Module ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (l : E→ₗ[ℂ] ℂ)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (i : I) (j : J)
    (z : SegrePuncturedChartVariables i j→ℂ) :
    MvPolynomial.eval z (segreActualAffineBilinearPolynomial i j (fun p q => l (C (a p) (b q)))) =
      l (C (actualSegreChartFirstVector a i j z) (actualSegreChartSecondVector b i j z)) := by
  simp only [segreActualAffineBilinearPolynomial,actualSegreChartFirstVector,
    actualSegreChartSecondVector,map_sum,map_mul,MvPolynomial.eval_C,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

#print axioms actual_segre_affine_bilinear_polynomial_evaluates_source
end PPTRank
