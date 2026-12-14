import Suite.RankV10ExteriorKoszulFockRepresentation
import Mathlib.Data.Fintype.Powerset
namespace PPTRank
open scoped BigOperators

theorem exterior_koszul_differential_raises_degree
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (w : M) (n : ℕ) (z : ExteriorAlgebra R M)
    (hz : z∈⋀[R]^n M) : exteriorKoszulDifferential w z∈⋀[R]^(n+1) M := by
  let E := LinearMap.range (ExteriorAlgebra.ι R : M→ₗ[R] ExteriorAlgebra R M)
  change ExteriorAlgebra.ι R w*z∈E^(n+1)
  have hz' : z∈E^n := hz
  have hw : ExteriorAlgebra.ι R w∈E^1 := by
    rw [pow_one]
    exact LinearMap.mem_range_self _ _
  rw [add_comm n 1,pow_add]
  exact Submodule.mul_mem_mul hw hz'

/-- Vacuum evaluation is linear; it forgets no scalar coefficient. -/
def koszulVacuumEvaluationLin {I R : Type*} [LinearOrder I] [CommRing R]
    [NoZeroDivisors R] [CharZero R] :
    ExteriorAlgebra R (I→R)→ₗ[R] (Finset I→R) where
  toFun := koszulVacuumEvaluation
  map_add' := by
    intro x y
    change (koszulFockRepresentation (x+y)) _=_
    rw [map_add]
    rfl
  map_smul' := by
    intro x y
    change (koszulFockRepresentation (x • y)) _=_
    rw [map_smul]
    rfl

/-- Each literal coordinate basis vector of the signed-subset model has
an exterior vacuum preimage of the same homogeneous degree. -/
theorem exterior_koszul_vacuum_graded_delta_preimage
    {I R : Type*} [LinearOrder I] [CommRing R] [NoZeroDivisors R] [CharZero R]
    (S : Finset I) : ∃ z∈⋀[R]^S.card (I→R),koszulVacuumEvaluation z=koszulSubsetDelta S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,?_,?_⟩
    · change (1 : ExteriorAlgebra R (I→R))∈
        (LinearMap.range (ExteriorAlgebra.ι R : (I→R)→ₗ[R] ExteriorAlgebra R (I→R)))^(0:ℕ)
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨1,map_one _⟩
    · unfold koszulVacuumEvaluation
      rw [map_one]
      rfl
  | @insert i S hi ih =>
    obtain ⟨z,hz,hEq⟩ := ih
    let w : I→R := fun j => if j=i then 1 else 0
    let α : R := (-1:R)^(cechPrecedingCount (insert i S) i)
    refine ⟨α • exteriorKoszulDifferential w z,?_,?_⟩
    · rw [Finset.card_insert_of_not_mem hi]
      exact Submodule.smul_mem _ _ (exterior_koszul_differential_raises_degree w _ z hz)
    · change koszulVacuumEvaluationLin (α • exteriorKoszulDifferential w z)=_
      rw [map_smul]
      change α • koszulVacuumEvaluation (exteriorKoszulDifferential w z)=_
      rw [koszul_vacuum_evaluation_commutes_with_exterior_differential,hEq]
      have H := koszul_coordinate_creation_on_absent_subset (R:=R) i S hi
      change weightedKoszulDifferential w (koszulSubsetDelta S)=
        (fun T => α*koszulSubsetDelta (insert i S) T) at H
      rw [H]
      funext T
      change α*(α*koszulSubsetDelta (insert i S) T)=_
      have hα : α*α=1 := by dsimp [α]; rw [←mul_pow]; simp
      rw [←mul_assoc,hα,one_mul]

/-- Every exact-degree signed-subset coefficient vector is represented
by an exterior element of that same degree. -/
theorem exterior_koszul_vacuum_surjects_on_graded_coordinate_arrays
    {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R] [NoZeroDivisors R] [CharZero R]
    (n : ℕ) (c : Finset I→R) (hc : ∀ s,s.card≠n→c s=0) :
    ∃ z∈⋀[R]^n (I→R),koszulVacuumEvaluation z=c := by
  classical
  choose f hf hEval using (fun s : Finset I => exterior_koszul_vacuum_graded_delta_preimage (R:=R) s)
  refine ⟨∑ s : Finset I,c s • f s,?_,?_⟩
  · apply Submodule.sum_mem
    intro s _
    by_cases hs : s.card=n
    · exact Submodule.smul_mem _ _ (hs ▸ hf s)
    · rw [hc s hs,zero_smul]
      exact Submodule.zero_mem _
  · change koszulVacuumEvaluationLin (∑ s : Finset I,c s • f s)=_
    rw [map_sum]
    simp only [map_smul]
    have E (s : Finset I) : koszulVacuumEvaluationLin (f s)=koszulSubsetDelta s := hEval s
    simp_rw [E]
    funext t
    change (∑ s : Finset I,c s • koszulSubsetDelta s) t=c t
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,koszulSubsetDelta]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s hs hn
      simp [Ne.symm hn]
    · simp

#print axioms exterior_koszul_differential_raises_degree
#print axioms exterior_koszul_vacuum_graded_delta_preimage
#print axioms exterior_koszul_vacuum_surjects_on_graded_coordinate_arrays
end PPTRank
