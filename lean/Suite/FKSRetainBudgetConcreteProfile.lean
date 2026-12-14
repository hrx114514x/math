import Suite.FKSRetainBudgetProfileInterface
import Suite.FKSGroupComponentCountProfile

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

theorem RetainedStarCatalogue.all_numeric_side_counts (F : ComponentFace ed h s t a b)
    (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) :
    ∀ f ∈ B.positivePivots (fun _ e => (ed (cover e)).card) t a,
      B.rankProfileCounts cover f b := by
  intro f hf
  obtain ⟨hf,hP⟩ : f ∈ a ∧ 0 < B.pivotResidual (fun _ e => (ed (cover e)).card) t f :=
    Finset.mem_filter.mp hf
  exact B.positive_pivot_cover_count_profile F L c cover hedge hh hs ht hli hc f hf hP

theorem RetainedStarCatalogue.concrete_side_profile (F : ComponentFace ed h s t a b)
    (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) (hmin : ∀ e, 2 ≤ (ed e).card) :
    let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
    let res := ∑ f ∈ a, B.pivotResidual rank t f
    let six := ∃ f ∈ B.positivePivots rank t a, B.pivotLeafCount (fun _ => True) f = 6
    SideResidualProfile ed b a res ∧
      (b.card = 3 → TripleDeficitClassification ed b res six) := by
  classical
  dsimp only
  let rank : Finset E → E → ℕ := fun _ e => (ed (cover e)).card
  let ρ := ∑ f ∈ a, B.pivotResidual rank t f
  have hcounts := B.all_numeric_side_counts F L c cover hedge hh hs ht hli hc
  have Hthree (H : b.card = 3) :=
    B.triple_profile_numeric_interface F L c cover hedge hh hs ht hli hc hmin H hcounts
  have Htwo (H : b.card = 2) :=
    B.pair_profile_numeric_interface F L c cover hedge hh hs ht hli hc hmin H hcounts
  refine ⟨⟨Finset.sum_nonneg (fun f _ => B.pivotResidual_nonneg _ _ _),
    B.sum_pivotResidual_le_third _ _ _,B.pivotResidual_fee_bound F L c cover hedge hh hs ht hli hc,
    ?_,Htwo,(fun H => (Hthree H).1),(fun H => (Hthree H).2.1)⟩,fun H => (Hthree H).2.2⟩
  intro hb
  exact B.sum_pivotResidual_single_cover F L c cover hedge hh hs ht hb hc

#print axioms RetainedStarCatalogue.concrete_side_profile
end
end FKS
