import Suite.RankV10ExteriorKoszulFockFaithful
import Suite.RankV10ExteriorKoszulGradePreservation
import Suite.RankV10CoordinateKoszulLocalizesExact
namespace PPTRank

/-- A literal invertible row change from the point-localized equations
to independent coordinate variables plus zeros transports the actual
weighted Koszul exactness in positive wedge degrees below the normal
rank. Both graded models are connected by the faithful vacuum map. -/
theorem clean_koszul_localized_GL_normal_coordinates_exact_reindexed
    {I J R S : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] [CommRing R] [CommRing S]
    [NoZeroDivisors S] [CharZero S]
    (L : Submonoid (MvPolynomial I R)) [Algebra (MvPolynomial I R) S] [IsLocalization L S]
    (inj : Function.Injective (algebraMap (MvPolynomial I R) S))
    (A : Finset I) (n : ℕ) (hn : n+1 < A.card)
    (w : J→S) (E : (J→S)≃ₗ[S](I→S))
    (hE : E w=fun i => if i∈A then algebraMap (MvPolynomial I R) S (MvPolynomial.X i) else 0)
    (c : Finset J→S) (degree : ∀ s,s.card≠n+1→c s=0)
    (closed : ∀ s,weightedKoszulDifferential w c s=0) :
    ∃ e : Finset J→S,(∀ s,s.card≠n→e s=0) ∧
      ∀ s,weightedKoszulDifferential w e s=c s := by
  obtain ⟨z,hz,hc⟩ := exterior_koszul_vacuum_surjects_on_graded_coordinate_arrays (n+1) c degree
  have hz0 : exteriorKoszulDifferential w z=0 := by
    apply exterior_koszul_vacuum_evaluation_injective
    rw [koszul_vacuum_evaluation_commutes_with_exterior_differential,hc]
    funext s
    exact (closed s).trans (by
      change (0:S)=koszulFockRepresentation (0 : ExteriorAlgebra S (J→S)) _ s
      rw [map_zero]
      rfl)
  let y := ExteriorAlgebra.map E.toLinearMap z
  have hy : y∈⋀[S]^(n+1) (I→S) := exterior_koszul_map_preserves_degree _ _ _ hz
  have hy0 : exteriorKoszulDifferential (E w) y=0 := by
    have H := congrArg (ExteriorAlgebra.map E.toLinearMap) hz0
    rwa [exterior_koszul_generator_change_commutes,map_zero] at H
  let a := koszulVacuumEvaluation y
  have haDegree : ∀ s,s.card≠n+1→a s=0 := exterior_koszul_vacuum_evaluation_preserves_degree _ _ hy
  have hClosed (s : Finset I) : weightedKoszulDifferential
      (fun i => if i∈A then algebraMap (MvPolynomial I R) S (MvPolynomial.X i) else 0) a s=0 := by
    rw [←hE]
    change weightedKoszulDifferential (E w) (koszulVacuumEvaluation y) s=0
    rw [←koszul_vacuum_evaluation_commutes_with_exterior_differential,hy0]
    change koszulFockRepresentation (0 : ExteriorAlgebra S (I→S)) _ s=0
    rw [map_zero]
    rfl
  obtain ⟨b,hb,hba⟩ := coordinate_koszul_localization_cycle_below_normal_rank_is_boundary
    L inj A (n+1) hn a haDegree hClosed
  have hbDeg (s : Finset I) (hs : s.card≠n) : b s=0 := hb s (by omega)
  obtain ⟨v,hv,hvb⟩ := exterior_koszul_vacuum_surjects_on_graded_coordinate_arrays n b hbDeg
  have hV : exteriorKoszulDifferential (E w) v=y := by
    apply exterior_koszul_vacuum_evaluation_injective
    rw [koszul_vacuum_evaluation_commutes_with_exterior_differential,hvb,hE]
    exact funext hba
  obtain ⟨q,hq,hqz⟩ := exterior_koszul_primitive_transport_under_invertible_generators E w n z ⟨v,hv,hV⟩
  refine ⟨koszulVacuumEvaluation q,exterior_koszul_vacuum_evaluation_preserves_degree _ _ hq,?_⟩
  intro s
  rw [←koszul_vacuum_evaluation_commutes_with_exterior_differential,hqz,hc]

/-- A literal invertible row change from the point-localized equations
to nonempty independent coordinates gives degree-zero Koszul
exactness in the literal signed-subset model. -/
theorem clean_koszul_localized_GL_normal_zero_degree_cycle_eq_zero_reindexed
    {I J R S : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] [CommRing R] [CommRing S]
    [NoZeroDivisors S] [CharZero S]
    (L : Submonoid (MvPolynomial I R)) [Algebra (MvPolynomial I R) S] [IsLocalization L S]
    (inj : Function.Injective (algebraMap (MvPolynomial I R) S))
    (A : Finset I) (hn : 0 < A.card)
    (w : J→S) (E : (J→S)≃ₗ[S](I→S))
    (hE : E w=fun i => if i∈A then algebraMap (MvPolynomial I R) S (MvPolynomial.X i) else 0)
    (c : Finset J→S) (degree : ∀ s,s.card≠0→c s=0)
    (closed : ∀ s,weightedKoszulDifferential w c s=0) :
    c=0 := by
  obtain ⟨z,hz,hc⟩ := exterior_koszul_vacuum_surjects_on_graded_coordinate_arrays (0) c degree
  have hz0 : exteriorKoszulDifferential w z=0 := by
    apply exterior_koszul_vacuum_evaluation_injective
    rw [koszul_vacuum_evaluation_commutes_with_exterior_differential,hc]
    funext s
    exact (closed s).trans (by
      change (0:S)=koszulFockRepresentation (0 : ExteriorAlgebra S (J→S)) _ s
      rw [map_zero]
      rfl)
  let y := ExteriorAlgebra.map E.toLinearMap z
  have hy : y∈⋀[S]^(0) (I→S) := exterior_koszul_map_preserves_degree _ _ _ hz
  have hy0 : exteriorKoszulDifferential (E w) y=0 := by
    have H := congrArg (ExteriorAlgebra.map E.toLinearMap) hz0
    rwa [exterior_koszul_generator_change_commutes,map_zero] at H
  let a := koszulVacuumEvaluation y
  have haDegree : ∀ s,s.card≠0→a s=0 := exterior_koszul_vacuum_evaluation_preserves_degree _ _ hy
  have hClosed (s : Finset I) : weightedKoszulDifferential
      (fun i => if i∈A then algebraMap (MvPolynomial I R) S (MvPolynomial.X i) else 0) a s=0 := by
    rw [←hE]
    change weightedKoszulDifferential (E w) (koszulVacuumEvaluation y) s=0
    rw [←koszul_vacuum_evaluation_commutes_with_exterior_differential,hy0]
    change koszulFockRepresentation (0 : ExteriorAlgebra S (I→S)) _ s=0
    rw [map_zero]
    rfl
  obtain ⟨b,hb,hba⟩ := coordinate_koszul_localization_cycle_below_normal_rank_is_boundary
    L inj A 0 hn a haDegree hClosed
  have hb0 : b=0 := by
    funext s
    exact hb s (by omega)
  rw [hb0] at hba
  have ha0 : a=0 := by
    funext s
    rw [←hba s]
    simp [weightedKoszulDifferential]
  have hyEq : y=0 := by
    apply exterior_koszul_vacuum_evaluation_injective
    change a=koszulVacuumEvaluationLin 0
    rw [ha0,map_zero]
  have hInj : Function.Injective (ExteriorAlgebra.map E.toLinearMap) := by
    apply ExteriorAlgebra.map_injective
    refine ⟨E.symm.toLinearMap,?_⟩
    exact LinearMap.ext fun t => E.symm_apply_apply t
  have hzEq : z=0 := by
    apply hInj
    rw [map_zero]
    exact hyEq
  rw [hzEq] at hc
  rw [←hc]
  change koszulVacuumEvaluationLin 0=0
  rw [map_zero]

#print axioms clean_koszul_localized_GL_normal_zero_degree_cycle_eq_zero_reindexed
#print axioms clean_koszul_localized_GL_normal_coordinates_exact_reindexed
end PPTRank
