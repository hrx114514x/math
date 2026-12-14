import Suite.FKSGroupGainCleanLargeActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1450000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

theorem RetainedStarCatalogue.gainLiveResidual_all_two_rate
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t : Finset E) (cover : E→E)
    (j : {c : C // c∈B.stars}) (H : 0<B.gainLiveResidual keep t cover j)
    (h2 : ∀ e,B.isLeaf e→label e=j.1→keep e→(ed (cover e)).card=2)
    (h5 : (B.gainLiveLow keep cover j).card≤5) :
    B.gainLiveResidual keep t cover j≤((B.gainLiveLow keep cover j).card-1:ℝ)/60 := by
  classical
  let drop := B.gainStarDrop j keep
  let live := (B.star j).two.subtype (fun e=>e∉drop)
  have hp := (B.gainLiveLow_rate keep t cover j H).1
  have hFour : 4≤live.card := by
    by_cases HFour : 4≤live.card
    · exact HFour
    · unfold RetainedStarCatalogue.gainLiveResidual at H
      rw [if_pos hp] at H
      have Hn : ¬4≤((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).card := HFour
      rw [dif_neg Hn] at H
      exact (lt_irrefl 0 H).elim
  let S := (B.star j).gain_restrict_two drop hFour
  let rank (e : {e : {e : E // label e=j.1} // e∉drop}) : ℕ := (ed (cover e.1.1)).card
  let D := (B.gainAdaptiveDouble keep t j.1).isSome
  have HE : B.gainLiveResidual keep t cover j=S.localResidual rank D := by
    unfold RetainedStarCatalogue.gainLiveResidual
    rw [if_pos hp]
    have H' : 4≤((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).card := hFour
    rw [dif_pos H']
  let U := (Finset.univ : Finset E).filter (fun e=>B.isLeaf e ∧ label e=j.1 ∧ keep e)
  have hL : B.gainLiveLow keep cover j=U := by
    ext e
    simp only [RetainedStarCatalogue.gainLiveLow,U,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun H=>⟨H.1,H.2.1,H.2.2.1⟩,?_⟩
    rintro ⟨hE,hL,hK⟩
    exact ⟨hE,hL,hK,by rw [h2 e hE hL hK]; decide⟩
  have hLc : live.card=(B.gainLiveLow keep cover j).card := by
    rw [hL]
    exact B.gainStarLive_card j keep
  have hN : live.card=4 ∨ live.card=5 := by rw [←hLc] at h5; omega
  rw [HE,←hLc]
  change S.localResidual rank D≤((S.two.card:ℝ)-1)/60
  change S.two.card=4 ∨ S.two.card=5 at hN
  rcases hN with H4|H5
  · rw [ActualStarPartition.localResidual,if_pos H4,H4,fourChoice]
    split <;> norm_num
  · rw [ActualStarPartition.localResidual,if_neg (show S.two.card≠4 by omega),H5]
    have Hf : (S.two.filter (fun e=>rank e<5)).card≤5 := (Finset.card_filter_le _ _).trans H5.le
    apply (min_le_right _ _).trans
    interval_cases n : (S.two.filter fun e=>rank e<5).card <;> norm_num [clippedLeafResidual,n]

/-- If the covering side is all two-edges and has at most four vertices,
the genuine residual obeys the sharper forest rate 1/60. -/
theorem RetainedStarCatalogue.gainLiveResidual_all_two_fee
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t side : Finset E) (cover : E→E)
    (J : Finset {c // c∈B.stars})
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hSide : side⊆t) (h4 : side.card≤4) (hRank : ∀ f∈side,(ed f).card=2)
    (hCov : ∀ j∈J,B.creditData.active t j.1→∀ e,B.isLeaf e→label e=j.1→keep e→
      cover e∈side ∧ B.leaf e∈ed (cover e)) :
    (∑ j∈J,B.gainLiveResidual keep t cover j)≤(2*(side.card:ℝ))/60 := by
  classical
  let rho := B.gainLiveResidual keep t cover
  let P := J.filter (fun j=>0<rho j)
  let L := B.gainLiveLow keep cover
  let center (j : {c // c∈B.stars}) := B.center j.1
  have hdata (j : {c // c∈B.stars}) (hj : j∈P) := B.gainLiveLow_rate keep t cover j (Finset.mem_filter.mp hj).2
  have hP (j : {c // c∈B.stars}) (hj : j∈P) : (L j).Nonempty := by
    have HH := (hdata j hj).2.1
    change 4≤(L j).card at HH
    exact Finset.card_pos.mp (by omega)
  have hd : P.toSet.PairwiseDisjoint L := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact hne (Subtype.ext ((Finset.mem_filter.mp he).2.2.1.symm.trans (Finset.mem_filter.mp hf).2.2.1))
  have hpoints (j : {c // c∈B.stars}) (hj : j∈P) (e : E) (he : e∈L j) :
      ed e⊆insert (center j) (side.biUnion ed) := by
    obtain ⟨_,hLeaf,hLab,hKeep,hR⟩ := Finset.mem_filter.mp he
    obtain ⟨hCover,hv⟩ := hCov j (Finset.mem_filter.mp hj).1 (hdata j hj).1 e hLeaf hLab hKeep
    obtain ⟨_,H⟩ := B.leaf_form e hLeaf
    rw [hLab] at H
    intro v hv'
    rw [← H] at hv'
    rcases (by simpa [center] using hv' : v=center j∨v=B.leaf e) with rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨cover e,hCover,hv⟩)
  have hC (j : {c // c∈B.stars}) (hj : j∈P) : Disjoint side (L j) := by
    apply Finset.disjoint_left.mpr
    intro e heS heL
    have ha := (hdata j hj).1 e (hSide heS)
    obtain ⟨_,hLeaf,hLab,_,_⟩ := Finset.mem_filter.mp heL
    exact ha.1 hLab
  have hCost (j : {c // c∈B.stars}) (hj : j∈P) :
      rho j≤(((L j).card:ℝ)-1)/60 := by
    have HL := component_two_cover_leaf_count ed (center j) side (L j) hli (hC j hj) hRank (hpoints j hj)
    exact B.gainLiveResidual_all_two_rate keep t cover j (Finset.mem_filter.mp hj).2
      (fun e hL hE hK=>hRank _ (hCov j (Finset.mem_filter.mp hj).1 (hdata j hj).1 e hL hE hK).1) (show (L j).card≤5 by omega)
  have HNat := component_pseudoforest_budget ed P L center side hli hd hP hpoints
  have HSum : (∑ j∈P,(((L j).card:ℝ)-1))= ((∑ j∈P,((L j).card-1):ℕ):ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun j hj=>by simpa only [Nat.cast_one] using (Nat.cast_sub (Finset.card_pos.mpr (hP j hj))).symm
  have HCap : (∑ f∈side,((ed f).card:ℝ))=2*(side.card:ℝ) := by
    calc
      _ = ∑ _f∈side,(2:ℝ) := Finset.sum_congr rfl (fun f hf=>by rw [hRank f hf]; rfl)
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have H1 : (∑ j∈P,(((L j).card:ℝ)-1))≤2*(side.card:ℝ) := by
    rw [HSum,← HCap]
    exact_mod_cast HNat
  have H2 := Finset.sum_le_sum hCost
  rw [← Finset.sum_div] at H2
  have HS : (∑ j∈P,rho j)=∑ j∈J,rho j := by
    unfold P
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun j _=>by
      by_cases H : 0<rho j
      · simp [H]
      · simp [H,le_antisymm (le_of_not_gt H) (B.gainLiveResidual_nonneg keep t cover j)])
  rw [HS] at H2
  exact H2.trans (div_le_div_of_nonneg_right H1 (by norm_num))

#print axioms RetainedStarCatalogue.gainLiveResidual_all_two_fee
end
end FKS
