import Suite.RankV10ActualWeightedKoszulSquareZero
import Suite.RankV10ExteriorKoszulGeneratorChange
namespace PPTRank
open scoped BigOperators

/-- Coordinate creation maps form a linear family of endomorphisms:
the maps are the actual signed-subset Koszul differential. -/
def koszulCreation {I R : Type*} [LinearOrder I] [CommRing R] :
    (I→R)→ₗ[R] Module.End R (Finset I→R) where
  toFun w :=
    { toFun := weightedKoszulDifferential w
      map_add' := by
        intro a b
        funext s
        change weightedKoszulDifferential w (fun u => a u+b u) s=_
        unfold weightedKoszulDifferential
        simp only [mul_add,Finset.sum_add_distrib]
        rfl
      map_smul' := by
        intro t a
        funext s
        change weightedKoszulDifferential w (fun u => t*a u) s=t*_
        unfold weightedKoszulDifferential
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring) }
  map_add' := by
    intro w v
    ext a s
    change weightedKoszulDifferential (fun i => w i+v i) a s=_
    unfold weightedKoszulDifferential
    simp only [mul_add,add_mul,Finset.sum_add_distrib]
    rfl
  map_smul' := by
    intro t w
    ext a s
    change weightedKoszulDifferential (fun i => t*w i) a s=t*_
    change (∑ i∈s, (-1:R)^(cechPrecedingCount s i)*(t*w i)*a (s.erase i)) =
      t*(∑ i∈s,(-1:R)^(cechPrecedingCount s i)*w i*a (s.erase i))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The weighted, signed coordinate model represents the exterior
algebra: the square-zero identity for each generator vector creates an
actual algebra homomorphism. -/
def koszulFockRepresentation {I R : Type*} [LinearOrder I] [CommRing R]
    [NoZeroDivisors R] [CharZero R] :
    ExteriorAlgebra R (I→R)→ₐ[R] Module.End R (Finset I→R) :=
  ExteriorAlgebra.lift R ⟨koszulCreation,fun w => by
    ext a s
    exact actual_weighted_koszul_differential_square_zero w a s⟩

def koszulSubsetDelta {I R : Type*} [LinearOrder I] [CommRing R] (S : Finset I) :
    Finset I→R := fun T => if T=S then 1 else 0

def koszulVacuumEvaluation {I R : Type*} [LinearOrder I] [CommRing R]
    [NoZeroDivisors R] [CharZero R] (z : ExteriorAlgebra R (I→R)) : Finset I→R :=
  koszulFockRepresentation z (koszulSubsetDelta ∅)

theorem koszul_vacuum_evaluation_commutes_with_exterior_differential
    {I R : Type*} [LinearOrder I] [CommRing R] [NoZeroDivisors R] [CharZero R]
    (w : I→R) (z : ExteriorAlgebra R (I→R)) :
    koszulVacuumEvaluation (exteriorKoszulDifferential w z)=
      weightedKoszulDifferential w (koszulVacuumEvaluation z) := by
  unfold koszulVacuumEvaluation
  change koszulFockRepresentation (ExteriorAlgebra.ι R w*z) _=_
  rw [map_mul]
  change koszulFockRepresentation (ExteriorAlgebra.ι R w) _=_
  unfold koszulFockRepresentation
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

/-- Creating a genuinely absent coordinate sends a basis vector of
the signed subset model to the next basis vector with the actual sign. -/
theorem koszul_coordinate_creation_on_absent_subset
    {I R : Type*} [LinearOrder I] [CommRing R] (i : I) (S : Finset I) (hi : i∉S) :
    weightedKoszulDifferential (fun j => if j=i then (1:R) else 0) (koszulSubsetDelta S) =
      fun T => (-1:R)^(cechPrecedingCount (insert i S) i)*koszulSubsetDelta (insert i S) T := by
  classical
  funext T
  unfold weightedKoszulDifferential koszulSubsetDelta
  by_cases hT : i∈T
  · rw [Finset.sum_eq_single_of_mem i hT]
    · simp only [if_pos rfl,mul_one]
      have hiff : T.erase i=S ↔ T=insert i S := by
        constructor
        · intro H
          rw [←H,Finset.insert_erase hT]
        · intro H
          rw [H,Finset.erase_insert hi]
      by_cases h : T=insert i S
      · rw [if_pos h,h,if_pos (Finset.erase_insert hi)]
        simp
      · rw [if_neg h,if_neg (fun x => h (hiff.mp x)),mul_zero,mul_zero]
    · intro j hj hne
      simp only [if_neg hne,mul_zero,zero_mul]
  · have h : T≠insert i S := fun H => hT (H.symm ▸ Finset.mem_insert_self _ _)
    rw [if_neg h,mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j≠i := fun H => hT (H ▸ hj)
    simp only [if_neg hne,mul_zero,zero_mul]

#print axioms koszul_vacuum_evaluation_commutes_with_exterior_differential
#print axioms koszul_coordinate_creation_on_absent_subset
end PPTRank
