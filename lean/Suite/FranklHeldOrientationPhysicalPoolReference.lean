import Suite.FranklHeldOrientationPhysicalPoolBudget
import Suite.FranklV22YZExteriorHeldOrientationFreeTensorD

namespace FranklHeldOrientationPhysicalPoolReference
open scoped BigOperators
open Finset FranklHeldOrientationFinite FranklHeldOrientationSourceTensor
open FranklHeldOrientationFixedCells
open FranklHeldOrientationFunctionWords (functionProductD)
open FranklV22YZExteriorHeldReference FranklV22YZExteriorHistoricalSeed
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklHeldOrientationPhysicalPool
open Set
noncomputable section

theorem source_pool_reference_eval {M k : ℕ} (K : k=4∨k=8)
    (v : Fin M→Fin 3) (b : FreeSite v→Bool) :
    push (fillPool v) (functionProductD (sourceBern K)).p (fillPool v b) =
      ∏ i,(sourceBern K).p (b i) :=
  push_inj_at (fillPool v) (fillPool_injective v) _ b

theorem source_pool_reference_outside {M k : ℕ} (K : k=4∨k=8)
    (v : Fin M→Fin 3) (b : Fin M→Bool) (h : b∉Set.range (fillPool v)) :
    push (fillPool v) (functionProductD (sourceBern K)).p b=0 :=
  push_outside (fillPool v) _ b h

variable {A : Type*} [Fintype A]

set_option maxHeartbeats 3200000 in
/-- Source 87d9/held-reference reduction for the literal full pooled
high word within any positive actual source count fiber. -/
theorem actual_held_full_pool_KL_budget {M N j : ℕ}
    (J : 2^j=4∨2^j=8) (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (v : Fin M→Fin 3)
    (df : (A×A)×(Fin j→A×A))
    (V : 0<commonMass (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) v)
    (pRef : Fin M→ℝ) (pRef_pos : ∀ i,pRef i∈Ioo (0:ℝ) 1) (dRef : Fin M→Bool×Bool) :
    KL (categoryLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df
          (fun z i=>retainedHighPoolBit H i z) v)
      (push (fillPool v) (functionProductD (sourceBern J)).p) ≤
      (heldOrientationExponent (2^j)/(2^j:ℝ)) *
      FranklV22YZEndpointGibbs.KL (actualHeldHighLaw p d H X v df) (heldReturnReference j pRef v dRef) := by
  apply exact_actual_pool_budget_from_gibbs J p p0 p1 d H X v df V pRef dRef
  simpa only [frozenHeldAbsence,actualHeldLaw] using
    actual_frozen_held_reference_KL_tensorD j J pRef pRef_pos v dRef
      (actualHeldLaw p p0 p1 d H X v df)

end
end FranklHeldOrientationPhysicalPoolReference
#print axioms FranklHeldOrientationPhysicalPoolReference.source_pool_reference_eval
#print axioms FranklHeldOrientationPhysicalPoolReference.source_pool_reference_outside
#print axioms FranklHeldOrientationPhysicalPoolReference.actual_held_full_pool_KL_budget

