import Suite.FKSGroupComponentResidualCounts
import Suite.FKSGroupComponentResidualForest

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E}
variable {label : E → E ⊕ E}

def RetainedStarCatalogue.pivotLeafCount
    (B : RetainedStarCatalogue ed label) (keep : E → Prop) (f : E) : ℕ :=
  open Classical in if hF : Sum.inl f ∈ B.stars then
    ((B.star ⟨Sum.inl f,hF⟩).two.filter (fun e => keep e.1)).card else 0

theorem RetainedStarCatalogue.pivotLeafCount_eq_filter
    (B : RetainedStarCatalogue ed label) (keep : E → Prop) [DecidablePred keep]
    (f : E) (hF : Sum.inl f ∈ B.stars) :
    B.pivotLeafCount keep f = ((B.star ⟨Sum.inl f,hF⟩).two.filter (fun e => keep e.1)).card := by
  classical
  unfold RetainedStarCatalogue.pivotLeafCount
  rw [dif_pos hF]
  congr 1
  ext u
  simp only [Finset.mem_filter]

theorem RetainedStarCatalogue.pivotLeafCount_all
    (B : RetainedStarCatalogue ed label) (f : E) (hF : Sum.inl f ∈ B.stars) :
    B.pivotLeafCount (fun _ => True) f = (B.star ⟨Sum.inl f,hF⟩).two.card := by
  classical
  rw [B.pivotLeafCount_eq_filter (fun _ => True) f hF,
    Finset.filter_eq_self.mpr (fun _ _ => trivial)]

def RetainedStarCatalogue.positivePivots
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t a : Finset E) : Finset E :=
  open Classical in a.filter (fun f => 0 < B.pivotResidual rank t f)

theorem RetainedStarCatalogue.sum_positive_pivots
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t a : Finset E) :
    (∑ f ∈ B.positivePivots rank t a,B.pivotResidual rank t f) =
      ∑ f ∈ a,B.pivotResidual rank t f := by
  classical
  unfold RetainedStarCatalogue.positivePivots
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases H : 0 < B.pivotResidual rank t f
  · simp [H]
  · simp [H,le_antisymm (le_of_not_gt H) (B.pivotResidual_nonneg rank t f)]

/-- The three numeric counts and pointwise residual caps of a positive
pivot. No scalar case for a low-cardinality covering side is assumed. -/
theorem RetainedStarCatalogue.positive_pivot_residual_stats
    (B : RetainedStarCatalogue ed label) (rank : Finset E → E → ℕ) (t : Finset E) (f : E)
    (H : 0 < B.pivotResidual rank t f) :
    let l := B.pivotLeafCount (fun _ => True) f
    let m := B.pivotLeafCount (fun e => rank t e<5) f
    let q := B.pivotLeafCount (fun e => rank t e=2) f
    4 ≤ l ∧ 4 ≤ m ∧
    (l=4 → B.pivotResidual rank t f ≤ 1/160) ∧
    (5 ≤ l → B.pivotResidual rank t f ≤ coverlistR l q ∧
      B.pivotResidual rank t f ≤ clippedLeafResidual m) := by
  classical
  obtain ⟨hf,ha,HE⟩ := B.pivotResidual_pos_data rank t f H
  let S := B.star ⟨Sum.inl f,hf⟩
  let dbl := (B.double t (Sum.inl f)).isSome
  let rk (u : {e : E // label e=.inl f}) := rank t u.1
  change B.pivotResidual rank t f = S.localResidual rk dbl at HE
  dsimp only
  rw [B.pivotLeafCount_all f hf, B.pivotLeafCount_eq_filter (fun e => rank t e<5) f hf,
    B.pivotLeafCount_eq_filter (fun e => rank t e=2) f hf]
  change 4 ≤ S.two.card ∧ 4 ≤ (S.two.filter (fun e => rk e<5)).card ∧ (S.two.card=4 → _) ∧ (5 ≤ S.two.card → _)
  have H' := H
  rw [HE] at H'
  have Hrate := S.localResidual_forest_rate rk dbl H'
  refine ⟨S.large_enough,Hrate.1,?_,?_⟩
  · intro ht
    rw [HE, ActualStarPartition.localResidual,if_pos ht,fourChoice]
    split <;> norm_num
  · intro ht
    have ht4 : S.two.card ≠ 4 := by omega
    rw [HE,ActualStarPartition.localResidual,if_neg ht4]
    exact ⟨min_le_left _ _,min_le_right _ _⟩

/-- The integer low-rank forest budget in the actual form required by
the two-side and three-side scalar cover-list sums. -/
theorem RetainedStarCatalogue.positive_pivots_integer_low_budget
    (F : ComponentFace ed h s t a b) (L : BlockerAssignment ed h s) (c : E → Option V)
    (B : RetainedStarCatalogue ed (L.partLabel c)) (cover : E → E)
    (hedge : ∀ e, (ed e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (ht : MaximalWeight ed h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hc : ∀ e, B.isLeaf e → B.creditData.active t (L.partLabel c e) →
      cover e ∈ t ∧ B.leaf e ∈ ed (cover e)) :
    let rank := fun (_ : Finset E) e => (ed (cover e)).card
    let P := B.positivePivots rank t a
    let m := B.pivotLeafCount (fun e => rank t e<5)
    (∑ f ∈ P,(m f-1)) ≤ ∑ g ∈ b.filter (fun g => (ed g).card ≤ 4),(ed g).card := by
  classical
  intro rank P m
  let center (f : E) := B.center (.inl f)
  let Q := b.filter (fun g => (ed g).card ≤ 4)
  let C (f : E) := coveredGroupClients L c f (center f) Q
  have cardeq (f : E) (hf : f ∈ P) : m f = (C f).card := by
    obtain ⟨hf,hP⟩ : f ∈ a ∧ 0 < B.pivotResidual rank t f := Finset.mem_filter.mp hf
    obtain ⟨hF,hAct,_⟩ := B.pivotResidual_pos_data rank t f hP
    have H := B.filtered_count_eq F L c cover hedge hh hs ht f hf hF hAct hc (fun g => (ed g).card≤4)
    change B.pivotLeafCount (fun e => (ed (cover e)).card < 5) f = _
    rw [B.pivotLeafCount_eq_filter (fun e => (ed (cover e)).card < 5) f hF]
    refine Eq.trans (congrArg Finset.card ?_) H
    ext u
    simp only [Finset.mem_filter,Nat.lt_succ_iff]
  have nt (f : E) (hf : f ∈ P) : (C f).Nonempty := by
    apply Finset.card_pos.mp
    have hP : 0 < B.pivotResidual rank t f := (Finset.mem_filter.mp hf).2
    have H := (B.positive_pivot_residual_stats rank t f hP).2.1
    change 4 ≤ m f at H
    rw [cardeq f hf] at H
    omega
  have H := actual_component_incidence_budget L c P b center hli nt
  change (∑ f ∈ P,((C f).card-1)) ≤ _ at H
  have He : (∑ f ∈ P,(m f-1)) = ∑ f ∈ P,((C f).card-1) := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [cardeq f hf]
  exact He.trans_le H

#print axioms RetainedStarCatalogue.positive_pivot_residual_stats
#print axioms RetainedStarCatalogue.positive_pivots_integer_low_budget
end
end FKS
