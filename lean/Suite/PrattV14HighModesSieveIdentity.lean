import Suite.PrattV14HighModesExpansion
import Suite.PrattV14SieveFourierGrouped

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def primitiveFreqAtomNatEquiv (r : ℕ) [NeZero r] :
    PrimitiveFreqAtom r ≃ ↥((Finset.range r).filter (fun a=>a.Coprime r)) where
  toFun a := ⟨a.val.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt a.val),a.prop⟩⟩
  invFun a := ⟨(a.val:ZMod r), by
    rw [ZMod.val_cast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.prop).1)]
    exact (Finset.mem_filter.mp a.prop).2⟩
  left_inv a := Subtype.ext (ZMod.natCast_zmod_val a.val)
  right_inv a := Subtype.ext
    (ZMod.val_cast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.prop).1))

/-- The high-frequency oscillation in the moment theorem is exactly
    the indicated part of the original grouped upper-sieve Fourier sum,
    with the original negative phase (not its opposite). -/
theorem actualHighFrequency_eq_grouped (R : Finset ℕ) (hR : ∀ r∈R,Squarefree r)
    (S : Finset ℕ) (c : ℕ→ℂ) (q : ℕ) :
    actualHighFrequencySum R hR S c q = ∑ r∈R,c r*sievePrimitiveFourier S q r := by
  classical
  letI (r : ↥R) : NeZero r.val := ⟨(hR r.val r.prop).ne_zero⟩
  unfold actualHighFrequencySum
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort R (fun r=>c r*sievePrimitiveFourier S q r)]
  apply Finset.sum_congr rfl
  intro r _
  unfold sievePrimitiveFourier
  rw [Finset.mul_sum]
  rw [← Finset.sum_coe_sort _ (fun a : ℕ=>c r.val*sieveFourierTerm S q r.val a)]
  apply Fintype.sum_equiv (primitiveFreqAtomNatEquiv r.val)
  intro a
  unfold sieveFourierTerm actualMomentFourierComplex
  rw [dif_pos (hR r.val r.prop)]
  change c r.val*(∑ m∈S,ZMod.stdAddChar (a.val*(m:ZMod r.val)))*
        ZMod.stdAddChar (-(a.val*squarefreeNegInvPerm _ _ (q:ZMod r.val))) =
      c r.val*((∑ m∈S,ZMod.stdAddChar (((a.val.val:ℕ):ZMod r.val)*(m:ZMod r.val))) *
        ZMod.stdAddChar (-((a.val.val:ℕ):ZMod r.val)*squarefreeNegInvPerm _ _ (q:ZMod r.val)))
  rw [ZMod.natCast_zmod_val,neg_mul,mul_assoc]

#print axioms primitiveFreqAtomNatEquiv
#print axioms actualHighFrequency_eq_grouped
end
end Pratt
