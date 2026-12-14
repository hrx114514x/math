import Suite.PrattV14ActualFrequencyEndpoint
import Suite.PrattV14EvenMomentExpansion
import Suite.PrattV14ActualCommonConductor

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 750000

theorem stdAddChar_conj_neg (r : ℕ) [NeZero r] (x : ZMod r) :
    conj (ZMod.stdAddChar x)=ZMod.stdAddChar (-x) := by
  have H : ZMod.toCircle (-x) = (ZMod.toCircle x)⁻¹ :=
    (ZMod.toCircle (N:=r)).map_neg_eq_inv x
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,H,Circle.coe_inv_eq_conj]

theorem primitive_zmod_negation (r : ℕ) [NeZero r] (a : ZMod r) :
    (-a).val.Coprime r ↔ a.val.Coprime r := by
  rw [← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  exact IsUnit.neg_iff a

theorem stdAddChar_fourier_norm_neg (r : ℕ) [NeZero r] (S : Finset ℕ) (a : ZMod r) :
    ‖∑ m∈S,ZMod.stdAddChar ((-a)*(m:ZMod r))‖ =
      ‖∑ m∈S,ZMod.stdAddChar (a*(m:ZMod r))‖ := by
  have H : (∑ m∈S,ZMod.stdAddChar ((-a)*(m:ZMod r))) =
      conj (∑ m∈S,ZMod.stdAddChar (a*(m:ZMod r))) := by
    rw [map_sum]
    simp_rw [neg_mul,stdAddChar_conj_neg]
  rw [H,Complex.norm_conj]

#print axioms primitive_zmod_negation
#print axioms stdAddChar_conj_neg
#print axioms stdAddChar_fourier_norm_neg
end
end Pratt
