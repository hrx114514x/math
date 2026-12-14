import Suite.PrattV14MomentTupleSum

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000

abbrev ActualHighMode (R : Finset ℕ) := (r : ↥R)×PrimitiveFreqAtom r.val

def actualHighFrequencySum (R : Finset ℕ) (hR : ∀ r∈R,Squarefree r)
    (S : Finset ℕ) (c : ℕ→ℂ) (q : ℕ) : ℂ := by
  classical
  letI (r : ↥R) : NeZero r.val := ⟨(hR r.val r.prop).ne_zero⟩
  exact ∑ x : ActualHighMode R,
    c x.1.val*actualMomentFourierComplex x.1.val S x.2.val *
      ZMod.stdAddChar (-(x.2.val*
        squarefreeNegInvPerm x.1.val (hR x.1.val x.1.prop) (q:ZMod x.1.val)))

theorem signedComplexValue_sum {Q : Type*} [Fintype Q] (s : Bool) (f : Q→ℂ) :
    signedComplexValue s (∑ a,f a)=∑ a,signedComplexValue s (f a) := by
  cases s <;> simp [signedComplexValue,map_sum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def highModeTupleEquiv (R : Finset ℕ) :
    (ι→ActualHighMode R) ≃ ((r : ι→↥R)×RawPrimitiveFrequency (fun i=>(r i).val)) where
  toFun a := ⟨fun i=>(a i).1,⟨fun i=>(a i).2.val,fun i=>(a i).2.prop⟩⟩
  invFun x i := ⟨x.1 i,⟨x.2.val i,x.2.prop i⟩⟩
  left_inv a := by
    funext i
    change Sigma.mk (a i).1 (a i).2 = a i
    exact Sigma.eta (a i)
  right_inv x := by cases x; rfl

/-- Exact expansion of the actual high-frequency moment, regrouped by
    the literal independent denominator tuple before each CRT interval
    estimate. Handles any subset of conjugated slots. -/
theorem actualHighFrequency_expansion (R : Finset ℕ) (hR : ∀ r∈R,Squarefree r)
    (S : Finset ℕ) (c : ℕ→ℂ) (sign : ι→Bool) (q N : ℕ) :
    (∑ j∈Finset.range N,∏ i,signedComplexValue (sign i) (actualHighFrequencySum R hR S c (q+j))) =
      ∑ r : ι→↥R, actualSignedTupleMoment (fun i=>(r i).val)
          (fun i=>hR (r i).val (r i).prop) S c sign q N := by
  classical
  letI (r : ↥R) : NeZero r.val := ⟨(hR r.val r.prop).ne_zero⟩
  letI (r : ι→↥R) : Fintype (RawPrimitiveFrequency (fun i=>(r i).val)) := by
    unfold RawPrimitiveFrequency
    letI (i : ι) : NeZero (r i).val := inferInstance
    infer_instance
  let f (j : ℕ) (i : ι) (x : ActualHighMode R) :=
    signedComplexValue (sign i)
      (c x.1.val*actualMomentFourierComplex x.1.val S x.2.val *
        ZMod.stdAddChar (-(x.2.val*squarefreeNegInvPerm x.1.val
          (hR x.1.val x.1.prop) ((q+j:ℕ):ZMod x.1.val))))
  have H (j : ℕ) :
      (∏ i,signedComplexValue (sign i) (actualHighFrequencySum R hR S c (q+j))) =
        ∑ a : ι→ActualHighMode R,∏ i,f j i (a i) := by
    unfold actualHighFrequencySum
    simp_rw [signedComplexValue_sum]
    exact Fintype.prod_sum (f j)
  simp_rw [H]
  rw [Finset.sum_comm]
  have Htuple : (∑ a : ι→ActualHighMode R, ∑ j∈Finset.range N,∏ i,f j i (a i)) =
      ∑ x : ((r : ι→↥R)×RawPrimitiveFrequency (fun i=>(r i).val)),
        ∑ j∈Finset.range N,∏ i,f j i ((highModeTupleEquiv R).symm x i) :=
    Fintype.sum_equiv (highModeTupleEquiv R) _ _ (fun a=>by rw [Equiv.symm_apply_apply])
  rw [Htuple,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  unfold actualSignedTupleMoment
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold f signedPrimitiveWeight signedActualPhase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [signedComplexValue_mul,← stdAddChar_conj_neg]
  cases hi : sign i <;> simp [signedComplexValue,hi,highModeTupleEquiv]

#print axioms actualHighFrequency_expansion
end
end Pratt
