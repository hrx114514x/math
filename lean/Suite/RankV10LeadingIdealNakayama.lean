import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic

namespace PPTRank

/-- Local multiplicity step: once the leading degree-k forms span
the k-th maximal-ideal layer, the actual ideal equals the k-th power.
No approximate leading coefficients or local length premise remains
after this Nakayama step. -/
theorem local_ideal_eq_power_of_leading_forms_span
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (k : ℕ)
    (hI : I ≤ IsLocalRing.maximalIdeal R ^ k)
    (hLead : IsLocalRing.maximalIdeal R ^ k ≤ I ⊔ IsLocalRing.maximalIdeal R ^ (k+1)) :
    I = IsLocalRing.maximalIdeal R ^ k := by
  let m := IsLocalRing.maximalIdeal R
  apply le_antisymm hI
  apply Submodule.le_of_le_smul_of_le_jacobson_bot
    (I := m) (N' := (m^k : Ideal R))
  · exact IsNoetherian.noetherian _
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  · rw [Ideal.smul_eq_mul,← pow_succ']
    exact hLead

#print axioms local_ideal_eq_power_of_leading_forms_span
end PPTRank
