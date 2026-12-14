import Suite.FKSRetainBudgetCriticalChoice
import Suite.FKSGroupComponentTreeCertificate
import Suite.FKSGroupComponentCatalogue

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V}

def CriticalDistribution.concreteComponentResidual (d : CriticalDistribution ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (t : Finset E) (a : Finset E) : ℝ :=
  ∑ f ∈ a, (d.catalogue v₀ he s hs c).pivotResidual
    (fun t e => (ed (d.cover v₀ he s hs c t e)).card) t f

theorem CriticalDistribution.concrete_sided_components_sum (d : CriticalDistribution ed)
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
      d.extreme.1 d.no_singleton (critical_support_no_parallel ed d)
  have hT := R.catalogue_star_pivots c₂ d.x v₀ d.weight_pos (d.maximizing t ht) he
      d.extreme.1 d.no_singleton (critical_support_no_parallel ed d)
  exact ⟨(d.catalogue v₀ he s hs c₁).left_totalResidual_components _ s t hS,
    (d.catalogue v₀ he t ht c₂).right_totalResidual_components _ s t hT⟩

/-- Only the deterministic certificates for the concrete residuals
remain; all outer matching and inner tie expectations use their actual
laws and preserve the original conditioned inequality. -/
theorem CriticalDistribution.comparison_of_concrete_certificates (d : CriticalDistribution ed)
    (v₀ : V) (he : ∀ e, (ed e).Nonempty)
    (H : ∀ s t (hs : 0 < d.law s) (ht : 0 < d.law t), 
      let L := d.assignment he s hs
      let R := d.assignment he t ht
      ∀ c ∈ L.allTieChoices, ∀ q ∈ R.allTieChoices, ∀ C ∈ listedMatchingComponents ed s t,
      ActualComponentCertificates L R C
        (d.concreteComponentResidual v₀ he t ht q s (rightMatchingComponent ed s t C))
        (d.concreteComponentResidual v₀ he s hs c t (leftMatchingComponent ed s t C))) :
    2*d.t*closedSurplus ed (discountMap ed d.x) ≤
      ∑ s : Finset E, ∑ t : Finset E, d.law s*d.law t*netLinkBudget ed s t := by
  classical
  apply d.actual_means_imply_comparison v₀ he
  intro s t hs ht
  let L := d.assignment he s hs
  let R := d.assignment he t ht
  let rot (q : E → Option V) C :=
    d.concreteComponentResidual v₀ he t ht q s (rightMatchingComponent ed s t C)
  let lor (c : E → Option V) C :=
    d.concreteComponentResidual v₀ he s hs c t (leftMatchingComponent ed s t C)
  have HC := actual_pair_over_ties_tree_certificate L R he d.weight_pos d.no_singleton
    (d.maximizing s hs) (d.maximizing t ht) rot lor (H s t hs ht)
  have hS (c : E → Option V) : (∑ C ∈ listedMatchingComponents ed s t, lor c C) =
      d.sampleResidual v₀ he s hs c t := (d.concrete_sided_components_sum v₀ he s t hs ht c c).1
  have hT (c : E → Option V) : (∑ C ∈ listedMatchingComponents ed s t, rot c C) =
      d.sampleResidual v₀ he t ht c s := (d.concrete_sided_components_sum v₀ he s t hs ht c c).2
  simp_rw [hS,hT] at HC
  simp only [CriticalDistribution.fee,CriticalDistribution.residualMean,dif_pos hs,dif_pos ht]
  change (∑ e ∈ t, ordinaryChoiceMean L e)+(∑ e ∈ s, ordinaryChoiceMean R e)+
      L.tieResidualMean (d.sampleResidual v₀ he s hs) t+
      R.tieResidualMean (d.sampleResidual v₀ he t ht) s ≤ _
  have HC' : (∑ e ∈ s,ordinaryChoiceMean R e)+(∑ e ∈ t,ordinaryChoiceMean L e)+
      R.tieResidualMean (d.sampleResidual v₀ he t ht) s+
      L.tieResidualMean (d.sampleResidual v₀ he s hs) t ≤ _ := HC
  linarith only [HC']

#print axioms CriticalDistribution.concrete_sided_components_sum
#print axioms CriticalDistribution.comparison_of_concrete_certificates
end
end FKS
