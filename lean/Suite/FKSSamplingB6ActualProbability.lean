import Suite.FKSSamplingB6OrientedProbability

namespace FKS
open scoped BigOperators
open SimpleGraph
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Actual clean B6 mark probability with original-side labels selected
before the third draw. Starting only with the literal component shape,
Lean extracts and orients the physical path and handles both bridge
and cycle returns. -/
theorem actual_clean_B6_mark_probability (ed : E → Finset V) (x : E → ℝ)
    (hx : x∈({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed) (h : E → ℝ) (τ σ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop) (s t : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t))
    (hShape : SamplingB6PossibleZeroShape ed h (priceHigh h τ s) (priceHigh h τ t) C)
    (hClean : C∉actualDirtyComponents ed h τ σ Bad s t)
    (hS : 0<P s) (hT : 0<P t) (hP : Law ed P)
    (hRanks : ∀ e,2 ≤ (ed e).card) (hFeas : Feasible ed x)
    (hMarg : ∀ e,rankFactor (ed e).card*marginal P e ≤ x e)
    (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hτ : 0<τ) (hσ : σ<1/5) (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    ∃ (eL eR : E) (hL : eL∈priceHigh h τ s) (hR : eR∈priceHigh h τ t),
      eL∈leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C ∧
      eR∈rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C ∧
      1/3 ≤ sampleBadMass P (fun u=>
        SamplingB6NewMarkClass ed h τ σ Bad t u (samplingPivotComponent ed h τ t u eR hR) ∨
        SamplingB6NewMarkClass ed h τ σ Bad s u (samplingPivotComponent ed h τ s u eL hL)) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  have hM (S : Finset E) (HS : 0<P S) : Matching ed (priceHigh h τ S) :=
    fun i hi j hj H=>hP.2.2 S HS i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 H
  obtain ⟨hAC,hBC,hLinks,hTwo,hRight,hLeft⟩ := hShape
  obtain ⟨l,r,hOldInj,hTag,D,w,p,hw,hPath,hPhys⟩ := actual_B6_has_ordered_physical_path ed a b C
    (hM s hS) (hM t hT) hAC hBC hLinks hTwo
  let old : Fin 6 → E := ![(l 0).val,(r 0).val,(l 1).val,(r 1).val,(l 2).val,(r 2).val]
  let v (i : Fin 7) := (w i).val
  have hv : Function.Injective v := fun _ _ H=>hw (Subtype.ext H)
  obtain ⟨hLA,hRB,_,_⟩ := matchingComponent_closures ed a b C
  let hf₁ : old 0∈a := hLA (l 0).property
  let hf₂ : old 1∈b := hRB (r 0).property
  let hf₅ : old 4∈a := hLA (l 2).property
  let hf₆ : old 5∈b := hRB (r 2).property
  have hf₃ : old 2∈a := hLA (l 1).property
  have hf₄ : old 3∈b := hRB (r 1).property
  have hLeftRej := hLeft (l 0).val (l 0).property
  have hRightRej := hRight (r 2).val (r 2).property
  have hOld (i : Fin 6) : ed (old i)={(w i.castSucc).val,(w i.succ).val} := (hPhys i).1
  have hArc (i : Fin 6) : s(w i.castSucc,w i.succ)∈p.edges := (hPhys i).2
  obtain ⟨⟨hOnly₀,hMiss₀,hLow₀,hPrice₀⟩,⟨hOnly₅,hMiss₅,hLow₅,hPrice₅⟩⟩ :=
    actual_ordered_B6_endpoint_context ed h τ σ Bad s t C l r v hv
      (hOld 0) (hOld 1) (hOld 4) (hOld 5) hTag hClean hh hLeftRej hRightRej
  rcases actual_six_path_orientation_rule w (h (old 0)) (h (old 5)) with H|H
  · refine ⟨old 0,old 1,hf₁,hf₂,(l 0).property,(r 0).property,?_⟩
    exact actual_B6_oriented_mark_probability ed x hx hxp hInj h τ σ P Bad s t D w hw
      old hOldInj hOld p hPath.isTrail hArc H hS hT hP hf₁ ⟨hf₂,hf₄,hf₆⟩
      hOnly₀ hLow₀ hPrice₀ hMiss₀ hRanks hFeas hMarg hh hne hτ hσ hTest
  · let wr (i : Fin 7) := w i.rev
    let er (i : Fin 6) := old i.rev
    obtain ⟨q,hq,HQ⟩ := actual_six_path_reversal (groundTwoComponent ed D) ed
      (fun i : D.supp=>i.val) w old p hPath hOld hArc
    have hOrient : (groundTwoComponent ed D).IsBridge s(wr 0,wr 1) ∨
        (¬(groundTwoComponent ed D).IsBridge s(wr 5,wr 6))∧h (er 5) ≤ h (er 0) := by
      change (groundTwoComponent ed D).IsBridge s(w 6,w 5) ∨
        (¬(groundTwoComponent ed D).IsBridge s(w 1,w 0))∧h (old 0) ≤ h (old 5)
      simpa only [Sym2.eq_swap (a:=w 6) (b:=w 5), Sym2.eq_swap (a:=w 1) (b:=w 0)] using H
    have HM := actual_B6_oriented_mark_probability ed x hx hxp hInj h τ σ P Bad t s D wr
      (hw.comp Fin.rev_injective) er (hOldInj.comp Fin.rev_injective) (fun i=>(HQ i).1) q hq.isTrail
      (fun i=>(HQ i).2) hOrient hT hS hP hf₆ ⟨hf₅,hf₃,hf₁⟩ hOnly₅ hLow₅ hPrice₅ hMiss₅
      hRanks hFeas hMarg hh hne hτ hσ hTest
    refine ⟨old 4,old 5,hf₅,hf₆,(l 2).property,(r 2).property,?_⟩
    change 1/3  ≤  sampleBadMass P (fun u=>
      SamplingB6NewMarkClass ed h τ σ Bad s u (samplingPivotComponent ed h τ s u (old 4) hf₅) ∨
      SamplingB6NewMarkClass ed h τ σ Bad t u (samplingPivotComponent ed h τ t u (old 5) hf₆)) at HM
    simpa only [or_comm] using HM

#print axioms actual_clean_B6_mark_probability
end
end FKS
