import Suite.RankV10ActualSegreChartCoordinateEvaluation
namespace PPTRank
open scoped BigOperators

theorem segre_punctured_coordinate_equiv_coordinate
    {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [Module ℂ A]
    (a : Basis I ℂ A) (i : I) (z : {k : I // k≠i}→ℂ) (k : I) :
    a.repr ((segrePuncturedCoordinateSpaceEquiv a i z):A) k=
      if h : k≠i then z ⟨k,h⟩ else 0 := by
  change a.repr (a.equivFun.symm (fun k => if h : k≠i then z ⟨k,h⟩ else 0)) k=_
  exact congrFun (a.equivFun.apply_symm_apply _) k

theorem actual_segre_chart_first_vector_coordinate
    {I J A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [Module ℂ A]
    (a : Basis I ℂ A) (i : I) (j : J) (z : SegrePuncturedChartVariables i j→ℂ) (k : I) :
    a.repr (actualSegreChartFirstVector a i j z) k=
      if h : k≠i then z (Sum.inl ⟨k,h⟩) else 1 := by
  classical
  simp only [actualSegreChartFirstVector,map_sum,Finsupp.finset_sum_apply,map_smul,Finsupp.smul_apply,
    smul_eq_mul,Basis.repr_self_apply]
  rw [Finset.sum_eq_single k]
  · by_cases H : k=i <;> simp [segreChartFirstPolynomial,H]
  · intro u _ hu
    simp [hu,Ne.symm hu]
  · simp

theorem actual_segre_chart_second_vector_coordinate
    {I J B : Type*} [Fintype J] [DecidableEq J] [AddCommGroup B] [Module ℂ B]
    (b : Basis J ℂ B) (i : I) (j : J) (z : SegrePuncturedChartVariables i j→ℂ) (k : J) :
    b.repr (actualSegreChartSecondVector b i j z) k=
      if h : k≠j then z (Sum.inr ⟨k,h⟩) else 1 := by
  classical
  simp only [actualSegreChartSecondVector,map_sum,Finsupp.finset_sum_apply,map_smul,Finsupp.smul_apply,
    smul_eq_mul,Basis.repr_self_apply]
  rw [Finset.sum_eq_single k]
  · by_cases H : k=j <;> simp [segreChartSecondPolynomial,H]
  · intro u _ hu
    simp [hu,Ne.symm hu]
  · simp

/-- Actual linear displacement in both normalized projective charts. -/
theorem actual_segre_projective_chart_affine_displacement
    {I J A B : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (a : Basis I ℂ A) (b : Basis J ℂ B) (i : I) (j : J)
    (z p : SegrePuncturedChartVariables i j→ℂ) :
    actualSegreChartFirstVector a i j (z+p)=actualSegreChartFirstVector a i j p+
      ((segrePuncturedCoordinateSpaceEquiv a i (fun k => z (Sum.inl k))):A) ∧
    actualSegreChartSecondVector b i j (z+p)=actualSegreChartSecondVector b i j p+
      ((segrePuncturedCoordinateSpaceEquiv b j (fun k => z (Sum.inr k))):B) := by
  constructor
  · apply a.repr.injective
    ext u
    rw [map_add,Finsupp.add_apply,actual_segre_chart_first_vector_coordinate,
      actual_segre_chart_first_vector_coordinate,segre_punctured_coordinate_equiv_coordinate]
    by_cases H : u=i
    · subst u; simp
    · simp [H,add_comm]
  · apply b.repr.injective
    ext u
    rw [map_add,Finsupp.add_apply,actual_segre_chart_second_vector_coordinate,
      actual_segre_chart_second_vector_coordinate,segre_punctured_coordinate_equiv_coordinate]
    by_cases H : u=j
    · subst u; simp
    · simp [H,add_comm]

#print axioms actual_segre_projective_chart_affine_displacement
end PPTRank
