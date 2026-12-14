import Suite.RankV10ExteriorKoszulSortedBasis
namespace PPTRank
open scoped BigOperators

/-- Every element of the true exterior algebra is spanned by the
ordered finite-subset monomials. No dimension argument over fields is
used, so the theorem applies to affine coordinate rings and stalks. -/
theorem exterior_koszul_sorted_subset_monomials_span
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R] :
    Submodule.span R (Set.range (exteriorKoszulSortedMonomial (I:=I) (R:=R)))=⊤ := by
  classical
  let S := Submodule.span R (Set.range (exteriorKoszulSortedMonomial (I:=I) (R:=R)))
  have hIn (t : Finset I) : exteriorKoszulSortedMonomial (R:=R) t∈ S := Submodule.subset_span ⟨t,rfl⟩
  have h1 : (1 : ExteriorAlgebra R (I→R))∈S := by
    simpa [exteriorKoszulSortedMonomial] using hIn ∅
  have hGen (i : I) (z : ExteriorAlgebra R (I→R)) (hz : z∈S) :
      ExteriorAlgebra.ι R (koszulCoordinateUnit i)*z∈S := by
    let L := LinearMap.mulLeft R (ExteriorAlgebra.ι R (koszulCoordinateUnit (R:=R) i))
    have H : S≤S.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      change ExteriorAlgebra.ι R (koszulCoordinateUnit i)*exteriorKoszulSortedMonomial u∈S
      rw [exterior_koszul_coordinate_multiplication_sorted]
      split_ifs
      · exact S.zero_mem
      · exact S.smul_mem _ (hIn _)
    exact H hz
  have hBasis (x : I→R) : x=∑ i,x i • koszulCoordinateUnit i := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,koszulCoordinateUnit]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hin
      simp [Ne.symm hin]
    · simp
  have hAll (a : ExteriorAlgebra R (I→R)) : ∀ z∈S,a*z∈S := by
    induction a using ExteriorAlgebra.induction with
    | algebraMap r =>
      intro z hz
      exact (Algebra.smul_def r z) ▸ S.smul_mem r hz
    | ι x =>
      intro z hz
      rw [hBasis x,map_sum,Finset.sum_mul]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul,smul_mul_assoc]
      exact S.smul_mem _ (hGen i z hz)
    | mul a b ha hb =>
      intro z hz
      rw [mul_assoc]
      exact ha _ (hb _ hz)
    | add a b ha hb =>
      intro z hz
      rw [add_mul]
      exact S.add_mem (ha _ hz) (hb _ hz)
  apply top_unique
  intro z _
  exact mul_one z ▸ hAll z 1 h1

/-- The sorted coordinate wedge is sent *exactly* to its delta vector. -/
theorem exterior_koszul_sorted_monomial_vacuum_eval
    {I R : Type*} [LinearOrder I] [CommRing R] [NoZeroDivisors R] [CharZero R]
    (S : Finset I) : koszulVacuumEvaluation (exteriorKoszulSortedMonomial (R:=R) S)=koszulSubsetDelta S := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hS : S.Nonempty
  · let i := S.min' hS
    let U := S.erase i
    have hi : i∈S := Finset.min'_mem _ _
    have hU : U ⊂ S := Finset.erase_ssubset hi
    have hiU : i∉U := Finset.not_mem_erase _ _
    have hSU : insert i U=S := Finset.insert_erase hi
    have hMin (j : I) (hj : j∈U) : i≤j := Finset.min'_le _ j (Finset.mem_of_mem_erase hj)
    have hMon : exteriorKoszulSortedMonomial (R:=R) S=
        exteriorKoszulDifferential (koszulCoordinateUnit i) (exteriorKoszulSortedMonomial U) := by
      rw [←hSU,exteriorKoszulSortedMonomial_insert_min i U hiU hMin]
      rfl
    rw [hMon,koszul_vacuum_evaluation_commutes_with_exterior_differential,ih U hU]
    have H := koszul_coordinate_creation_on_absent_subset (R:=R) i U hiU
    change weightedKoszulDifferential (koszulCoordinateUnit i) (koszulSubsetDelta U)=_ at H
    rw [H,exteriorKoszulCount_insert_least U i hMin,hSU]
    simp
  · have h0 : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    have H : exteriorKoszulSortedMonomial (I:=I) (R:=R) ∅=1 := by simp [exteriorKoszulSortedMonomial]
    rw [H]
    unfold koszulVacuumEvaluation
    rw [map_one]
    rfl

/-- Explicit left inverse for the vacuum evaluation on the entire
exterior algebra over a characteristic-zero domain, including stalks. -/
theorem exterior_koszul_vacuum_evaluation_injective
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R] [NoZeroDivisors R] [CharZero R] :
    Function.Injective (koszulVacuumEvaluation (I:=I) (R:=R)) := by
  classical
  let assemble : (Finset I→R)→ₗ[R] ExteriorAlgebra R (I→R) :=
    { toFun := fun c => ∑ s : Finset I,c s • exteriorKoszulSortedMonomial s
      map_add' := by
        intro a b
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,smul_eq_mul,RingHom.id_apply] }
  have hDelta (s : Finset I) : assemble (koszulSubsetDelta s)=exteriorKoszulSortedMonomial s := by
    change (∑ t : Finset I, (if t=s then (1:R) else 0) • exteriorKoszulSortedMonomial t)=_
    rw [Finset.sum_eq_single s]
    · simp
    · intro t ht h
      simp [h]
    · simp
  let L := assemble.comp (koszulVacuumEvaluationLin (I:=I) (R:=R))-LinearMap.id
  have H : (⊤ : Submodule R (ExteriorAlgebra R (I→R)))≤LinearMap.ker L := by
    rw [←exterior_koszul_sorted_subset_monomials_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change assemble (koszulVacuumEvaluation (exteriorKoszulSortedMonomial s))-exteriorKoszulSortedMonomial s=0
    rw [exterior_koszul_sorted_monomial_vacuum_eval,hDelta,sub_self]
  have hLeft (z : ExteriorAlgebra R (I→R)) : assemble (koszulVacuumEvaluation z)=z := by
    exact sub_eq_zero.mp (H (show z∈(⊤ : Submodule R (ExteriorAlgebra R (I→R))) from Submodule.mem_top))
  intro x y h
  rw [←hLeft x,←hLeft y,h]

#print axioms exterior_koszul_sorted_subset_monomials_span
#print axioms exterior_koszul_sorted_monomial_vacuum_eval
#print axioms exterior_koszul_vacuum_evaluation_injective
end PPTRank
