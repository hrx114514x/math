import Suite.FranklV22YZExteriorHistoricalEntropyChain
import Suite.FranklV22YZExteriorS4ConditionalTC

namespace FranklHeldOrientationSubsetTC
open scoped BigOperators
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open FranklV22YZExteriorHistoricalSeed (conditional_entropy_of_refinement_le)
noncomputable section
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω I V B : Type*} [Fintype Ω] [Fintype I] [Fintype V] [Fintype B]
  [DecidableEq I] [DecidableEq V] [DecidableEq B]

/-- Same original measure and condition: a literal coordinate subset's
conditional total correlation cannot exceed that of the full word. -/
theorem conditionalTC_restrict_le (p : Ω→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (U : Ω→I→B) (v : Ω→V) (df : Ω) (s : Finset I) :
    conditionalTC p (fun z (i : {i // i∈s})=>U z i.val) v ≤ conditionalTC p U v := by
  let L (z : Ω) (i : {i : I // i∈s}) := U z i.val
  let R (z : Ω) (i : {i : I // i∉s}) := U z i.val
  let f (w : I→B) : ({i : I // i∈s}→B)×({i : I // i∉s}→B) :=
    (fun i=>w i.val,fun i=>w i.val)
  let g (w : ({i : I // i∈s}→B)×({i : I // i∉s}→B)) (i : I) : B :=
    if h : i∈s then w.1 ⟨i,h⟩ else w.2 ⟨i,h⟩
  have F : pair L R=f ∘ U := rfl
  have G : U=g ∘ pair L R := by
    funext z i
    by_cases h : i∈s <;> simp [g,pair,L,R,h]
  have rel : hc p U v=hc p (pair L R) v := by
    unfold FranklV22YZReceiptFuture.cond
    have J : hObs p (pair v U)=hObs p (pair v (pair L R)) :=
      det_relabel_equal p p0 _ _
        ⟨fun w=>(w.1,f w.2),by rw [F]; rfl⟩
        ⟨fun w=>(w.1,g w.2),by rw [G]; rfl⟩
    rw [J]
  have R1 : hc p R (pair v L)≤hc p R v :=
    conditional_entropy_of_refinement_le p p0 p1 v (pair v L) Prod.fst (fun _=>rfl) df R
  have R2 := actual_conditional_TC_nonnegative p p0 p1 v df R
  have H := conditional_entropy_pair_chain p p0 L R v
  have T : (∑ i : {i : I // i∈s},hc p (fun z=>L z i) v)+
      (∑ i : {i : I // i∉s},hc p (fun z=>R z i) v) =∑ i,hc p (fun z=>U z i) v := by
    have E : Finset.Subtype.fintype s = Subtype.fintype (fun i : I=>i∈s) :=
      Subsingleton.elim _ _
    simpa only [←E,L,R] using
      (Fintype.sum_subtype_add_sum_subtype (fun i=>i∈s) (fun i=>hc p (fun z=>U z i) v))
  change conditionalTC p L v≤conditionalTC p U v
  unfold conditionalTC at R2 ⊢
  linarith only [T,rel,H,R1,R2]

end
end FranklHeldOrientationSubsetTC
#print axioms FranklHeldOrientationSubsetTC.conditionalTC_restrict_le

