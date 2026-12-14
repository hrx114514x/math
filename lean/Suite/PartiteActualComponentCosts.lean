import Suite.PartiteActualAdjustedCharge
import Suite.FKSGroupComponentFinal

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {edges : E→Finset V} {h : E→ℝ} {s t a b : Finset E}

theorem partite_adjusted_side_bound {A : BlockerAssignment edges h t} (pa : PartiteTiePalette A)
    (side : Finset E) (rank : ∀ e,4≤(edges e).card) :
    (∑ e∈side,partiteAdjustedCost pa e)≤(2/3)*(side.card:ℝ) := by
  calc
    _≤∑ _e∈side,(2/3:ℝ) := Finset.sum_le_sum (fun e _=>partite_adjusted_cost_general pa rank e)
    _=_ := by simp [nsmul_eq_mul,mul_comm]

theorem partite_component_center_zero
    (F : ComponentFace edges h s t a b) {A : BlockerAssignment edges h t}
    (p : PartiteTiePalette A) (hh : ∀ e,0<h e) (size : a.card=1) :
    (∑ e∈a,partiteAdjustedCost p e)=0 := by
  obtain ⟨e,he⟩:=Finset.card_eq_one.mp size
  have H := F.left_union
  have HW := F.balance.symm
  rw [he,Finset.singleton_biUnion] at H
  rw [he,Finset.sum_singleton,←H] at HW
  have l : loss edges t h e=0 := by unfold loss; rw [HW,sub_self]
  rw [he,Finset.sum_singleton]
  exact partite_adjusted_cost_strict p e (by simpa [l] using hh (A.pivot e))

theorem partite_component_two_side
    (F : ComponentFace edges h s t a b) {A : BlockerAssignment edges h t}
    (p : PartiteTiePalette A) (rank : ∀ e,4≤(edges e).card)
    (size : a.card=2) (tree : a.card+b.card=(componentLinks edges a b).card+1) :
    (∑ e∈a,partiteAdjustedCost p e)≤1 := by
  obtain ⟨e,f,ne,eq⟩:=Finset.card_eq_two.mp size
  obtain ⟨u,⟨g,inter⟩,w⟩:=F.two_vertex_data ne eq tree
  rw [eq,Finset.sum_insert (by simpa using ne),Finset.sum_singleton]
  have B1 := partite_adjusted_cost_general p rank e
  have B2 := partite_adjusted_cost_general p rank f
  by_cases E : 2*loss edges t h e<h (A.pivot e)
  · rw [partite_adjusted_cost_strict p e E]
    linarith only [B2]
  by_cases FF : 2*loss edges t h f<h (A.pivot f)
  · rw [partite_adjusted_cost_strict p f FF]
    linarith only [B1]
  obtain ⟨he,hf⟩:=actual_two_vertex_both_tied A b e f g u inter w
    (le_of_not_gt E) (le_of_not_gt FF)
  linarith only [partite_adjusted_cost_tie p rank e he,partite_adjusted_cost_tie p rank f hf]

theorem partite_component_star_bound
    (F : ComponentFace edges h s t a b) {A : BlockerAssignment edges h s}
    {B : BlockerAssignment edges h t} (pA : PartiteTiePalette A) (pB : PartiteTiePalette B)
    (rank : ∀ e,4≤(edges e).card) (hh : ∀ e,0<h e) (a1 : a.card=1) (b1 : 1≤b.card)
    (tree : a.card+b.card=(componentLinks edges a b).card+1) :
    (∑ e∈a,partiteAdjustedCost pB e)+(∑ e∈b,partiteAdjustedCost pA e)≤
      2*((componentLinks edges a b).card:ℝ)-((a.card:ℝ)+(b.card:ℝ)) := by
  have tr : (a.card:ℝ)+(b.card:ℝ)=((componentLinks edges a b).card:ℝ)+1 := by exact_mod_cast tree
  have zero := partite_component_center_zero F pB hh a1
  rw [zero,zero_add]
  by_cases B1 : b.card=1
  · rw [partite_component_center_zero F.symm pA hh B1]
    have z : (componentLinks edges a b).card=1 := by omega
    norm_num [a1,B1,z]
  by_cases B2 : b.card=2
  · have sw : b.card+a.card=(componentLinks edges b a).card+1 := by
      rw [componentLinks_card_swap,add_comm b.card]
      exact tree
    have U := partite_component_two_side F.symm pA rank B2 sw
    norm_num [a1,B2] at tr ⊢
    linarith only [U,tr]
  have L := partite_adjusted_side_bound pA b rank
  have R : (3:ℝ)≤b.card := by exact_mod_cast (show 3≤b.card by omega)
  norm_num [a1] at tr ⊢
  linarith only [L,tr,R]

/-- Every actual connected matching-link component obeys the
partite corrected charge bound. This proves all stars, paths, and
the two remaining five-vertex shapes, not just large components. -/
theorem partite_actual_component_adjusted_budget
    (A : BlockerAssignment edges h s) (B : BlockerAssignment edges h t)
    (pA : PartiteTiePalette A) (pB : PartiteTiePalette B)
    (hedge : ∀ e,(edges e).Nonempty) (hh : ∀ e,0<h e) (rank : ∀ e,4≤(edges e).card)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (C : MatchingLinkComponent edges s t) :
    (∑ e∈leftMatchingComponent edges s t C,partiteAdjustedCost pB e)+
      (∑ e∈rightMatchingComponent edges s t C,partiteAdjustedCost pA e)≤
      2*((actualComponentLinks edges s t C).card:ℝ)-(actualComponentVertices edges s t C).card := by
  classical
  let a := leftMatchingComponent edges s t C
  let b := rightMatchingComponent edges s t C
  have Hn : (actualComponentVertices edges s t C).card=a.card+b.card :=
    actualComponentVertices_card edges s t C
  have Hd : (actualComponentLinks edges s t C).card=(componentLinks edges a b).card :=
    actualComponentLinks_card edges s t C
  have F : ComponentFace edges h s t a b := actual_component_face edges h s t C hedge hh hs ht
  obtain ⟨A0,B0⟩:=actual_component_nonempty_sides edges h s t C hedge hh hs ht
  have a1 : 1≤a.card := Finset.card_pos.mpr A0
  have b1 : 1≤b.card := Finset.card_pos.mpr B0
  have AL := partite_adjusted_side_bound pB a rank
  have BL := partite_adjusted_side_bound pA b rank
  change (∑ e∈a,partiteAdjustedCost pB e)+(∑ e∈b,partiteAdjustedCost pA e)≤_
  rw [Hn,Hd,Nat.cast_add]
  rcases actual_component_graph_card_cases edges s t C with ⟨_,tree⟩|⟨_,cycle⟩
  · rw [Hn,Hd] at tree
    have T : (a.card:ℝ)+(b.card:ℝ)=((componentLinks edges a b).card:ℝ)+1 := by exact_mod_cast tree
    by_cases large : 6≤a.card+b.card
    · have G : (6:ℝ)≤(a.card:ℝ)+(b.card:ℝ) := by exact_mod_cast large
      linarith only [AL,BL,G,T]
    · by_cases A1 : a.card=1
      · exact partite_component_star_bound F pA pB rank hh A1 b1 tree
      have sw : b.card+a.card=(componentLinks edges b a).card+1 := by
        rw [componentLinks_card_swap,add_comm b.card]
        exact tree
      by_cases B1 : b.card=1
      · have R := partite_component_star_bound F.symm pB pA rank hh B1 a1 sw
        simpa only [componentLinks_card_swap,add_comm] using R
      have sizes : (a.card=2 ∧ b.card=2)∨(a.card=2 ∧ b.card=3)∨(a.card=3 ∧ b.card=2) := by omega
      rcases sizes with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
      · have A2 := partite_component_two_side F pB rank x tree
        have B2 := partite_component_two_side F.symm pA rank y sw
        norm_num [x,y] at T ⊢
        linarith only [A2,B2,T]
      · have A2 := partite_component_two_side F pB rank x tree
        norm_num [x,y] at BL T ⊢
        linarith only [A2,BL,T]
      · have B2 := partite_component_two_side F.symm pA rank y sw
        norm_num [x,y] at AL T ⊢
        linarith only [AL,B2,T]
  · rw [Hn,Hd] at cycle
    have Cyc : (a.card:ℝ)+(b.card:ℝ)≤((componentLinks edges a b).card:ℝ) := by exact_mod_cast cycle
    have HA : 0≤(a.card:ℝ) := by positivity
    have HB : 0≤(b.card:ℝ) := by positivity
    linarith only [AL,BL,Cyc,HA,HB]

theorem partite_actual_pair_adjusted_budget
    (A : BlockerAssignment edges h s) (B : BlockerAssignment edges h t)
    (pA : PartiteTiePalette A) (pB : PartiteTiePalette B)
    (he : ∀ e,(edges e).Nonempty) (hh : ∀ e,0<h e) (rank : ∀ e,4≤(edges e).card)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t) :
    (∑ e∈s,partiteAdjustedCost pB e)+(∑ e∈t,partiteAdjustedCost pA e)≤netLinkBudget edges s t := by
  have B' (C : MatchingLinkComponent edges s t) (_ : C∈listedMatchingComponents edges s t) :=
    partite_actual_component_adjusted_budget A B pA pB he hh rank hs ht C
  have H := conditional_component_cost_sum edges s t _ B'
  simpa only [Finset.sum_add_distrib,sum_left_matchingComponents,sum_right_matchingComponents] using H

#print axioms partite_actual_pair_adjusted_budget
end
end FKS
