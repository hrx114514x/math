import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
namespace PPTRank

/-- Clean conormal generation is enough for literal equality of stalk
ideals: no multiplicity or embedded component remains in the local zero
scheme, once the conormal-basis assertion is instantiated. -/
theorem clean_conormal_generation_stalk_ideals_eq
    {R : Type*} [CommRing R] [IsLocalRing R] (I J : Ideal R)
    (hIJ : I≤J) (finite : (J : Submodule R R).FG)
    (conormal : (J : Submodule R R)≤(I : Submodule R R)⊔
      IsLocalRing.maximalIdeal R • (J : Submodule R R)) :
    I=J := by
  apply le_antisymm hIJ
  exact Submodule.le_of_le_smul_of_le_jacobson_bot finite
    (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)) conormal

#print axioms clean_conormal_generation_stalk_ideals_eq
end PPTRank
