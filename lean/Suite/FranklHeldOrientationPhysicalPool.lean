import Suite.FranklHeldOrientationFixedCells
import Suite.FranklHeldOrientationPoolAverage
import Suite.FranklHeldOrientationFunctionWordsD
import Suite.FranklV22YZExteriorHeldOrientationActualLaw

namespace FranklHeldOrientationPhysicalPool
open scoped BigOperators
open Finset FranklHeldOrientationFinite FranklHeldOrientationSourceTensor
open FranklHeldOrientationFixedCells FranklHeldOrientationPoolAverage
open FranklHeldOrientationFunctionWords (functionProductD)
open FranklV22YZExteriorHeldReference FranklV22YZExteriorHistoricalSeed
open FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
noncomputable section
variable {A : Type*} [Fintype A]

private theorem actual_held_nonneg_normalized {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (v : Fin M→Fin 3)
    (df : (A×A)×(Fin j→A×A)) :
    (∀ z,0≤actualHeldHighLaw p d H X v df z) ∧ ∑ z,actualHeldHighLaw p d H X v df z=1 := by
  let u := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  constructor
  · intro z
    unfold actualHeldHighLaw categoryLaw oneReturnEvent
    exact sum_nonneg (fun y _=> by
      split
      · exact (common_law_exact_factor u o df W.1 W.2).2.2.1 v y
      · exact le_rfl)
  · exact categoryLaw_normalized u W.1 W.2 o df (projectActualHeldHigh H v) v

def actualHeldLaw {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (v : Fin M→Fin 3)
    (df : (A×A)×(Fin j→A×A)) : Law (Fin j→HeldHighPair v) :=
  ⟨actualHeldHighLaw p d H X v df,(actual_held_nonneg_normalized p p0 p1 d H X v df).1,
    (actual_held_nonneg_normalized p p0 p1 d H X v df).2⟩

theorem heldPool_no_fixed_difference {M j : ℕ} (v : Fin M→Fin 3) (j0 : j≠0)
    (s : Fin j→Bool) (w : Fin j→HeldHighPair v) :
    heldPoolPresent w s = fillPool v (fun i=> !(heldPoolPresent w s i.val)) := by
  have E : (fun i : FreeSite v=> !(heldPoolPresent w s i.val)) =
      (fun i=>decide (heldReturnIndexEquiv j v w i=s)) := by
    funext i
    have G := actual_frozen_orientation_unique_omission w s i
    cases C : heldPoolPresent w s i.val <;> simp_all
  exact (actual_held_pool_fills_free j0 w s).trans (congrArg (fillPool v) E.symm)

theorem source_presence_kl_from_free {M j : ℕ} (v : Fin M→Fin 3) (j0 : j≠0)
    (s : Fin j→Bool) (w : (Fin j→HeldHighPair v)→ℝ) (ref : (FreeSite v→Bool)→ℝ) :
    KL (push (fun z=>heldPoolPresent z s) w) (push (fillPool v) ref) =
      KL (push (fun z (i : FreeSite v)=> !(heldPoolPresent z s i.val)) w) ref := by
  let f (z : Fin j→HeldHighPair v) (i : FreeSite v) := !(heldPoolPresent z s i.val)
  have E : (fun z=>heldPoolPresent z s) = fillPool v ∘ f := by
    funext z
    exact heldPool_no_fixed_difference v j0 s z
  rw [E,←push_compose f]
  exact KL_push_injective (fillPool v) (fillPool_injective v) _ _

theorem exact_actual_full_pool_from_held_sum {M N j : ℕ}
    (J : 2^j=4∨2^j=8) (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (v : Fin M→Fin 3)
    (df : (A×A)×(Fin j→A×A))
    (V : 0<commonMass (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) v)
    (S : ℝ) (tensor : (∑ s : Fin j→Bool,
      KL (push (fun (z : Fin j→HeldHighPair v) (i : FreeSite v)=> !(heldPoolPresent z s i.val))
        (actualHeldHighLaw p d H X v df)) (functionProductD (sourceBern J)).p)≤S) :
    KL (categoryLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df
          (fun z i=>retainedHighPoolBit H i z) v)
       (push (fillPool v) (functionProductD (sourceBern J)).p)≤S/(2^j:ℝ) := by
  have j0 : j≠0 := by intro E; subst j; norm_num at J
  let ref : (Fin M→Bool)→ℝ := push (fillPool v) (functionProductD (sourceBern J)).p
  let D (s : Fin j→Bool) : ℝ :=
    KL (push (fun (z : Fin j→HeldHighPair v)=>heldPoolPresent z s)
      (actualHeldHighLaw p d H X v df)) ref
  let D0 := KL (categoryLaw (retainedSourceAndReturns p d H X j)
    (actualSourceHighCount H ∘ Prod.fst) df (fun z i=>retainedHighPoolBit H i z) v) ref
  have DD (s : Fin j→Bool) : D s=D0 := by
    unfold D D0
    rw [native_push_eq_gibbs,actual_held_high_pool_push p p0 p1 d H X v df V s]
    rw [actual_held_all_orientation_marginals_equal p p0 d H X (actualSourceHighCount H) v s df V]
  have DS : (∑ s,D s)≤S := by
    unfold D ref
    simp_rw [source_presence_kl_from_free v j0]
    exact tensor
  let s₀ : Fin j→Bool := fun _=>false
  have U := equal_marginal_share s₀ D (fun s=>(DD s).trans (DD s₀).symm) S DS
  rw [DD s₀] at U
  simpa [D0,ref,Fintype.card_fun] using U

end
end FranklHeldOrientationPhysicalPool
#print axioms FranklHeldOrientationPhysicalPool.actualHeldLaw
#print axioms FranklHeldOrientationPhysicalPool.exact_actual_full_pool_from_held_sum
