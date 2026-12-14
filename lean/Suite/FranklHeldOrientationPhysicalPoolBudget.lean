import Suite.FranklHeldOrientationPhysicalPool

namespace FranklHeldOrientationPhysicalPool
open scoped BigOperators
open Finset FranklHeldOrientationFinite FranklHeldOrientationSourceTensor
open FranklHeldOrientationFixedCells FranklHeldOrientationPoolAverage
open FranklHeldOrientationFunctionWords (functionProductD)
open FranklV22YZExteriorHeldReference FranklV22YZExteriorHistoricalSeed
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
noncomputable section
variable {A : Type*} [Fintype A]

theorem actual_free_bernoulli_ref_positive {M k : ℕ} (K : k=4∨k=8)
    (v : Fin M→Fin 3) (b : FreeSite v→Bool) :
    0<(functionProductD (sourceBern K)).p b := by
  change 0<∏ i,(sourceBern K).p (b i)
  have H : (1:ℝ)<(k:ℝ) := by rcases K with K|K <;> rw [K] <;> norm_num
  have P : 0<(1:ℝ)/(k:ℝ) := div_pos zero_lt_one (zero_lt_one.trans H)
  have R : (1:ℝ)/(k:ℝ)<1 := (div_lt_one (zero_lt_one.trans H)).2 H
  apply prod_pos
  intro i _
  cases E : b i
  · exact sub_pos.mpr R
  · exact P

theorem exact_actual_pool_budget_from_gibbs {M N j : ℕ}
    (J : 2^j=4∨2^j=8) (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (v : Fin M→Fin 3)
    (df : (A×A)×(Fin j→A×A))
    (V : 0<commonMass (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) v)
    (pRef : Fin M→ℝ) (dRef : Fin M→Bool×Bool)
    (tensor : (∑ s : Fin j→Bool,FranklV22YZEndpointGibbs.KL
      (FranklV22YZEndpointGibbs.push
        (fun (z : Fin j→HeldHighPair v) (i : FreeSite v)=> !(heldPoolPresent z s i.val))
        (actualHeldHighLaw p d H X v df)) (functionProductD (sourceBern J)).p)≤
      heldOrientationExponent (2^j)*
      FranklV22YZEndpointGibbs.KL (actualHeldHighLaw p d H X v df) (heldReturnReference j pRef v dRef)) :
    KL (categoryLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df
          (fun z i=>retainedHighPoolBit H i z) v)
      (push (fillPool v) (functionProductD (sourceBern J)).p) ≤
      (heldOrientationExponent (2^j)/(2^j:ℝ)) *
      FranklV22YZEndpointGibbs.KL (actualHeldHighLaw p d H X v df) (heldReturnReference j pRef v dRef) := by
  let P := actualHeldLaw p p0 p1 d H X v df
  have K (s : Fin j→Bool) :
      KL (push (fun (z : Fin j→HeldHighPair v) (i : FreeSite v)=> !(heldPoolPresent z s i.val)) P.p)
            (functionProductD (sourceBern J)).p =
      FranklV22YZEndpointGibbs.KL
          (FranklV22YZEndpointGibbs.push
            (fun (z : Fin j→HeldHighPair v) (i : FreeSite v)=> !(heldPoolPresent z s i.val)) P.p)
            (functionProductD (sourceBern J)).p := by
    let f (z : Fin j→HeldHighPair v) (i : FreeSite v) := !(heldPoolPresent z s i.val)
    refine (finite_kl_source (push f P.p) _ (pushLaw f P).nonneg (actual_free_bernoulli_ref_positive J v)).trans ?_
    rw [native_push_eq_gibbs]
  have C : (∑ s : Fin j→Bool,
      KL (push (fun (z : Fin j→HeldHighPair v) (i : FreeSite v)=> !(heldPoolPresent z s i.val))
        P.p) (functionProductD (sourceBern J)).p) ≤ heldOrientationExponent (2^j)*
      FranklV22YZEndpointGibbs.KL (actualHeldHighLaw p d H X v df) (heldReturnReference j pRef v dRef) := by
    simp_rw [K]
    exact tensor
  have U := exact_actual_full_pool_from_held_sum J p p0 p1 d H X v df V _ C
  exact U.trans_eq (by ring)

end
end FranklHeldOrientationPhysicalPool
#print axioms FranklHeldOrientationPhysicalPool.exact_actual_pool_budget_from_gibbs
