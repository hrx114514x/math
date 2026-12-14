import Suite.FranklHeldOrientationPoolProduct
import Suite.FranklHeldOrientationPosteriorTC
import Suite.FranklV22YZExteriorHistoricalOriginalPastChain

namespace FranklHeldOrientationChronologicalTC
open scoped BigOperators
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZExteriorHeldReference FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorS4JPre FranklV22YZExteriorS4IStar
open FranklHeldOrientationPoolProduct FranklHeldOrientationPhysicalPoolReference
open FranklHeldOrientationPosteriorTC FranklHeldOrientationSourceTensor
open FranklHeldOrientationFixedCells (fillPool)
open FranklHeldOrientationFunctionWords (functionProductD)
noncomputable section
local notation "GKL" => FranklV22YZEndpointGibbs.KL
local notation "FKL" => FranklHeldOrientationFinite.KL
local notation "fpush" => FranklHeldOrientationFinite.push
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A : Type*} [Fintype A]

theorem conditional_one_bit_is_seed {M N j : ℕ} (j0 : j≠0)
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (v : Fin M→Fin 3) (df : (A×A)×(Fin j→A×A))
    (V : 0<commonMass (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) v)
    (i : Fin M) (b : Bool) :
    categoryLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst)
      df (retainedHighPoolBit H i) v b = poolSiteRef j (v i) b := by
  let w := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let u := retainedHighPoolBit (j:=j) H i
  have U := actual_recovered_count_pool_success p p0 p1 d H X j j0 i (actualSourceHighCount H)
    (fun v=>v i) (fun _=>rfl) df v V
  change categoryLaw w o df u v true = sourceSeedPresence j (v i) at U
  cases b
  · have W := retained_original_and_returns_normalized p p0 p1 d H X j
    have T := categoryLaw_normalized w W.1 W.2 o df u v
    rw [Fintype.sum_bool,U] at T
    change categoryLaw w o df u v false = 1-sourceSeedPresence j (v i)
    linarith only [T]
  · exact U

theorem kl_equal_on_supported {S : Type*} [Fintype S] (P Q : S→ℝ)
    (Pn : ∀ x,0≤P x) (Spt : ∀ x,0<P x→0<Q x) : FKL P Q=GKL P Q := by
  unfold FranklHeldOrientationFinite.KL FranklV22YZEndpointGibbs.KL
  apply sum_congr rfl
  intro x _
  rcases eq_or_lt_of_le (Pn x) with Z|Z
  · simp [←Z,FranklV22ThreeCopyKLGroup.term]
  · rw [FranklV22ThreeCopyKLGroup.term_log Z.le (Spt x Z),mul_sub]

theorem actual_held_weighted_TC_KL_budget {M N j : ℕ}
    (J : 2^j=4∨2^j=8) (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (df : (A×A)×(Fin j→A×A))
    (pRef : Fin M→ℝ) (R : ∀ i,pRef i∈Set.Ioo (0:ℝ) 1) (dRef : Fin M→Bool×Bool) :
    let w := retainedSourceAndReturns p d H X j
    let o := actualSourceHighCount H ∘ Prod.fst
    let U := fun z i=>retainedHighPoolBit H i z
    conditionalTC w U o ≤ (heldOrientationExponent (2^j)/(2^j:ℝ)) *
      ∑ v,commonMass w o v * GKL (actualHeldHighLaw p d H X v df) (heldReturnReference j pRef v dRef) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let U := fun z i=>retainedHighPoolBit (j:=j) H i z
  change conditionalTC w U o ≤ _
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have j0 : j≠0 := by intro h; subst j; norm_num at J
  rw [conditionalTC_as_weighted_posterior_product w W.1 W.2 o df U,mul_sum]
  apply sum_le_sum
  intro v _
  have Nonneg := (common_law_exact_factor w o df W.1 W.2).1 v
  rcases eq_or_lt_of_le Nonneg with Z|V
  · change commonMass w o v * _ ≤ _ * (commonMass w o v * _)
    simp [←Z]
  let P := categoryLaw w o df U v
  have En (x : Fin M→Bool) : 0≤P x :=
    FranklV22YZExteriorActualMarkedReceiptTower.event_nonneg _
      ((common_law_exact_factor w o df W.1 W.2).2.2.1 v) _
  let Q (x : Fin M→Bool) := ∏ i,categoryLaw w o df (fun z=>U z i) v (x i)
  have QS : ∀ x,0<P x→0<Q x := by
    intro x Xp
    apply prod_pos
    intro i _
    change 0<categoryLaw w o df ((fun u : Fin M→Bool=>u i) ∘ U) v (x i)
    rw [←FranklV22YZExteriorS4ConditionalInfo.push_category_law w o df U v (fun u=>u i)]
    apply Xp.trans_le
    unfold FranklV22YZEndpointGibbs.push
    exact single_le_sum (fun y _=>En y) (by simp)
  have Qeq : Q = fpush (fillPool v) (functionProductD (sourceBern J)).p := by
    funext x
    rw [filled_product_ref]
    apply prod_congr rfl
    intro i _
    exact conditional_one_bit_is_seed j0 p p0 p1 d H X v df V i (x i)
  have L := actual_held_full_pool_KL_budget J p p0 p1 d H X v df V pRef R dRef
  change FKL P (fpush (fillPool v) (functionProductD (sourceBern J)).p)≤_ at L
  rw [←Qeq,kl_equal_on_supported P Q En QS] at L
  simpa only [w,o,U,P,Q,mul_left_comm] using mul_le_mul_of_nonneg_left L V.le

end
end FranklHeldOrientationChronologicalTC
#print axioms FranklHeldOrientationChronologicalTC.actual_held_weighted_TC_KL_budget

