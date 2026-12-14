import Suite.FKSRetainBudgetCriticalComponents
import Suite.FKSRetainBudgetConcreteProfile
import Suite.FKSGroupComponentCatalogueSix

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem CriticalDistribution.actual_component_certificate (ed : E → Finset V)
    (d : CriticalDistribution ed) (v₀ : V) (he : ∀ e, (ed e).Nonempty)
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

/-- Original Section 6 comparison on the critical law. No imported
comparison or residual estimate is axiomatized. -/
theorem later_FKS_comparison_actual : LaterFKSComparison V := by
  classical
  intro F _ _ ed he d
  have hv : Nonempty V := by
    by_cases hF : Nonempty F
    · obtain ⟨e⟩ := hF
      obtain ⟨v,_⟩ := he e
      exact ⟨v⟩
    · letI : IsEmpty F := not_nonempty_iff.mp hF
      have H := d.surplus_positive
      simp [closedSurplus] at H
  obtain ⟨v₀⟩ := hv
  apply d.comparison_of_concrete_certificates v₀ he
  intro s t hs ht
  dsimp only
  intro c _ q _ C _
  exact d.actual_component_certificate ed v₀ he s t hs ht c q C

/-- General nonuniform finite FKS: simultaneous exact rank-discounted
edge marginals for every nonempty-edge feasible fractional matching. -/
theorem general_nonuniform_FKS : GeneralFKS V E :=
  fullFKS_of_later_comparison later_FKS_comparison_actual

#print axioms CriticalDistribution.actual_component_certificate
#print axioms later_FKS_comparison_actual
#print axioms general_nonuniform_FKS
end
end FKS
