import Suite.FKSEqualityBoundaryLaw
import Suite.FKSRetainBudgetComplete

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V}

def EqualityBoundaryLaw.concreteComponentResidual (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) (a : Finset E) : ℝ :=
  ∑ f ∈ a, (d.catalogue v₀ he s hs c).pivotResidual
    (fun t e => (ed (d.cover v₀ he s hs c t e)).card) t f

theorem EqualityBoundaryLaw.concrete_sided_components_sum (d : EqualityBoundaryLaw ed)
    (v₀ : V) (he : ∀ e, (ed e).Nonempty)
    (s t : Finset E) (hs : 0 < d.law s) (ht : 0 < d.law t)
    (c₁ c₂ : E → Option V) :
    ((∑ C ∈ listedMatchingComponents ed s t,
      d.concreteComponentResidual v₀ he s hs c₁ t (leftMatchingComponent ed s t C)) =
      d.sampleResidual v₀ he s hs c₁ t) ∧
    ((∑ C ∈ listedMatchingComponents ed s t,
      d.concreteComponentResidual v₀ he t ht c₂ s (rightMatchingComponent ed s t C)) =
      d.sampleResidual v₀ he t ht c₂ s) := by
  let L := d.assignment he s hs
  let R := d.assignment he t ht
  have hS := L.catalogue_star_pivots c₁ d.x v₀ d.weight_pos (d.maximizing s hs) he
      d.extreme.1 d.no_singleton d.support_no_parallel
  have hT := R.catalogue_star_pivots c₂ d.x v₀ d.weight_pos (d.maximizing t ht) he
      d.extreme.1 d.no_singleton d.support_no_parallel
  exact ⟨(d.catalogue v₀ he s hs c₁).left_totalResidual_components _ s t hS,
    (d.catalogue v₀ he t ht c₂).right_totalResidual_components _ s t hT⟩

theorem EqualityBoundaryLaw.actual_component_certificate (ed : E → Finset V)
    (d : EqualityBoundaryLaw ed) (v₀ : V) (he : ∀ e, (ed e).Nonempty)
    (s t : Finset E) (hs : 0 < d.law s) (ht : 0 < d.law t)
    (c q : E → Option V) (C : MatchingLinkComponent ed s t) :
    ActualComponentCertificates (d.assignment he s hs) (d.assignment he t ht) C
      (d.concreteComponentResidual v₀ he t ht q s (rightMatchingComponent ed s t C))
      (d.concreteComponentResidual v₀ he s hs c t (leftMatchingComponent ed s t C)) := by
  classical
  let a := leftMatchingComponent ed s t C
  let b := rightMatchingComponent ed s t C
  let L := d.assignment he s hs
  let R := d.assignment he t ht
  let B := d.catalogue v₀ he s hs c
  let D := d.catalogue v₀ he t ht q
  let covB := d.cover v₀ he s hs c t
  let covD := d.cover v₀ he t ht q s
  let rB : Finset E → E → ℕ := fun _ e => (ed (covB e)).card
  let rD : Finset E → E → ℕ := fun _ e => (ed (covD e)).card
  have sopt := d.maximizing s hs
  have topt := d.maximizing t ht
  have F : ComponentFace ed d.w s t a b :=
    actual_component_face ed d.w s t C he d.weight_pos sopt topt
  have hli := feasible_all_columns_independent ed d.x d.extreme d.fractional_pos
  have hB := B.concrete_side_profile F L c covB he d.weight_pos sopt topt hli
    (d.cover_spec v₀ he s hs c t ht) d.no_singleton
  have hD := D.concrete_side_profile F.symm R q covD he d.weight_pos topt sopt hli
    (d.cover_spec v₀ he t ht q s hs) d.no_singleton
  refine ⟨hD.1,hB.1,?_,?_,?_⟩
  · intro Hb HR
    exact D.sum_pivotResidual_star_rejected_zero F.symm R q rD he d.weight_pos topt sopt Hb HR
  · intro Ha HL
    exact B.sum_pivotResidual_star_rejected_zero F L c rB he d.weight_pos sopt topt Ha HL
  · intro Htree Ha Hb
    exact actual_catalogues_three_side_certificate F L R c q B D rB rD he d.weight_pos sopt topt
      hli Ha Hb Htree (hD.2 Ha) (hB.2 Hb)


theorem EqualityBoundaryLaw.pair_actual_mean (d : EqualityBoundaryLaw ed)
    (v₀ : V) (he : ∀ e, (ed e).Nonempty) (s t : Finset E)
    (hs : 0 < d.law s) (ht : 0 < d.law t) :
    d.fee he s t+d.fee he t s+d.residualMean v₀ he s t+d.residualMean v₀ he t s ≤
      netLinkBudget ed s t := by
  classical
  let L := d.assignment he s hs
  let R := d.assignment he t ht
  let rot (q : E → Option V) C :=
    d.concreteComponentResidual v₀ he t ht q s (rightMatchingComponent ed s t C)
  let lor (c : E → Option V) C :=
    d.concreteComponentResidual v₀ he s hs c t (leftMatchingComponent ed s t C)
  have HC := actual_pair_over_ties_tree_certificate L R he d.weight_pos d.no_singleton
    (d.maximizing s hs) (d.maximizing t ht) rot lor (fun c _ q _ C _ => d.actual_component_certificate ed v₀ he s t hs ht c q C)
  have hS (c : E → Option V) : (∑ C ∈ listedMatchingComponents ed s t, lor c C) =
      d.sampleResidual v₀ he s hs c t := (d.concrete_sided_components_sum v₀ he s t hs ht c c).1
  have hT (c : E → Option V) : (∑ C ∈ listedMatchingComponents ed s t, rot c C) =
      d.sampleResidual v₀ he t ht c s := (d.concrete_sided_components_sum v₀ he s t hs ht c c).2
  simp_rw [hS,hT] at HC
  simp only [EqualityBoundaryLaw.fee,EqualityBoundaryLaw.residualMean,dif_pos hs,dif_pos ht]
  change (∑ e ∈ t, ordinaryChoiceMean L e)+(∑ e ∈ s, ordinaryChoiceMean R e)+
      L.tieResidualMean (d.sampleResidual v₀ he s hs) t+
      R.tieResidualMean (d.sampleResidual v₀ he t ht) s ≤ _
  have HC' : (∑ e ∈ s,ordinaryChoiceMean R e)+(∑ e ∈ t,ordinaryChoiceMean L e)+
      R.tieResidualMean (d.sampleResidual v₀ he t ht) s+
      L.tieResidualMean (d.sampleResidual v₀ he s hs) t ≤ _ := HC
  linarith only [HC']


#print axioms EqualityBoundaryLaw.actual_component_certificate
#print axioms EqualityBoundaryLaw.pair_actual_mean
end
end FKS
