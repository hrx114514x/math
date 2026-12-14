import Suite.FKSGroupGainIndexedAdaptiveLedger
import Suite.FKSComponentForest
import Suite.FKSComponentCharges

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

def RetainedStarCatalogue.gainLiveResidual
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t : Finset E) (cover : E→E)
    (j : {c : C // c∈B.stars}) : ℝ :=
    if B.creditData.active t j.1 then
      let drop := B.gainStarDrop j keep
      if hh : 4 ≤ ((B.star j).two.subtype (fun e => e∉drop)).card then
        ((B.star j).gain_restrict_two drop hh).localResidual
          (fun e => (ed (cover e.1.1)).card) (B.gainAdaptiveDouble keep t j.1).isSome
      else 0
    else 0

theorem RetainedStarCatalogue.gainLiveResidual_nonneg
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t : Finset E) (cover : E→E)
    (j : {c : C // c∈B.stars}) : 0 ≤ B.gainLiveResidual keep t cover j := by
  unfold RetainedStarCatalogue.gainLiveResidual
  split
  · dsimp only
    split
    · exact ActualStarPartition.localResidual_nonneg _ _ _
    · exact le_rfl
  · exact le_rfl

/-- Exact low-cover finite set used by the filtered star forest budget. -/
def RetainedStarCatalogue.gainLiveLow (B : RetainedStarCatalogue ed label)
    (keep : E→Prop) (cover : E→E) (j : {c : C // c∈B.stars}) : Finset E :=
  Finset.univ.filter (fun e => B.isLeaf e ∧ label e=j.1 ∧ keep e ∧ (ed (cover e)).card<5)

theorem RetainedStarCatalogue.gainLiveLow_rate
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t : Finset E) (cover : E→E)
    (j : {c : C // c∈B.stars}) (H : 0 < B.gainLiveResidual keep t cover j) :
    B.creditData.active t j.1 ∧ 4 ≤ (B.gainLiveLow keep cover j).card ∧
      B.gainLiveResidual keep t cover j ≤ ((B.gainLiveLow keep cover j).card-1:ℝ)/42 := by
  classical
  let drop := B.gainStarDrop j keep
  let live := (B.star j).two.subtype (fun e => e∉drop)
  have hActive : B.creditData.active t j.1 := by
    by_contra Hn
    simp [RetainedStarCatalogue.gainLiveResidual,Hn] at H
  have hFour : 4 ≤ live.card := by
    by_cases HFour : 4 ≤ live.card
    · exact HFour
    · unfold RetainedStarCatalogue.gainLiveResidual at H
      rw [if_pos hActive] at H
      have Hn : ¬4 ≤ ((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).card := HFour
      rw [dif_neg Hn] at H
      exact (lt_irrefl 0 H).elim
  let S := (B.star j).gain_restrict_two drop hFour
  let rank (e : {e : {e : E // label e=j.1} // e∉drop}) : ℕ := (ed (cover e.1.1)).card
  let D := (B.gainAdaptiveDouble keep t j.1).isSome
  have HE : B.gainLiveResidual keep t cover j=S.localResidual rank D := by
    unfold RetainedStarCatalogue.gainLiveResidual
    rw [if_pos hActive]
    have H' : 4 ≤ ((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).card := hFour
    rw [dif_pos H']
  have HR := S.localResidual_forest_rate rank D (HE ▸ H)
  let L₀ := live.filter (fun e=>rank e<5)
  have Hcard : L₀.card=(B.gainLiveLow keep cover j).card := by
    have HH : L₀.image (fun e=>e.1.1)=B.gainLiveLow keep cover j := by
      ext e
      constructor
      · intro he
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
        have HL : q.1.1∈live.image (fun e=>e.1.1) :=
          Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp hq).1,rfl⟩
        change q.1.1∈(((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).image
          (fun e=>e.1.1)) at HL
        rw [B.gainStarLive_image] at HL
        obtain ⟨_,hqL,hqEq,hqK⟩ := Finset.mem_filter.mp HL
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqL,hqEq,hqK,(Finset.mem_filter.mp hq).2⟩
      · intro he
        obtain ⟨_,hL,hE,hK,hRank⟩ := Finset.mem_filter.mp he
        have H : e∈(((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).image (fun e=>e.1.1)) := by
          rw [B.gainStarLive_image]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL,hE,hK⟩
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp H
        exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hRank⟩,rfl⟩
    rw [← HH,Finset.card_image_of_injective _ (fun _ _ H=>Subtype.ext (Subtype.ext H))]
  change 4 ≤ L₀.card ∧ S.localResidual rank D≤((L₀.card:ℝ)-1)/42 at HR
  rw [Hcard,← HE] at HR
  exact ⟨hActive,HR⟩

/-- Genuine non-deleted catalogue residuals on one side of an actual
clean component obey the original pseudoforest budget as soon as
the chosen covers are localized to the opposing side. -/
theorem RetainedStarCatalogue.gainLiveResidual_forest_fee
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t side : Finset E) (cover : E→E)
    (J : Finset {c : C // c∈B.stars})
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence ed v e))
    (hCov : ∀ j∈J, B.creditData.active t j.1 → ∀ e,
      B.isLeaf e → label e=j.1 → keep e → cover e∈side ∧ B.leaf e∈ed (cover e)) :
    (∑ j∈J,B.gainLiveResidual keep t cover j)≤∑ f∈side,componentSideFee (ed f).card := by
  classical
  let rho := B.gainLiveResidual keep t cover
  let P := J.filter (fun j=>0<rho j)
  let S := side.filter (fun f=>(ed f).card≤4)
  let L := B.gainLiveLow keep cover
  have hdata (j : {c : C // c∈B.stars}) (hj : j∈P) :=
    B.gainLiveLow_rate keep t cover j (Finset.mem_filter.mp hj).2
  have hP (j : {c : C // c∈B.stars}) (hj : j∈P) : (L j).Nonempty := by
    have HH := (hdata j hj).2.1
    change 4 ≤ (L j).card at HH
    exact Finset.card_pos.mp (by omega)
  have hdis : P.toSet.PairwiseDisjoint L := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    have HE := (Finset.mem_filter.mp he).2.2.1
    have HF := (Finset.mem_filter.mp hf).2.2.1
    exact hne (Subtype.ext (HE.symm.trans HF))
  have hpoints (j : {c : C // c∈B.stars}) (hj : j∈P) (e : E) (he : e∈L j) :
      ed e⊆insert (B.center j.1) (S.biUnion ed) := by
    obtain ⟨_,hLeaf,hLab,hKeep,hRank⟩ := Finset.mem_filter.mp he
    obtain ⟨hCover,hv⟩ := hCov j (Finset.mem_filter.mp hj).1 (hdata j hj).1 e hLeaf hLab hKeep
    obtain ⟨_,H⟩ := B.leaf_form e hLeaf
    rw [hLab] at H
    intro v hv'
    rw [← H] at hv'
    rcases (by simpa using hv' : v=B.center j.1∨v=B.leaf e) with rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨cover e,Finset.mem_filter.mpr ⟨hCover,by omega⟩,hv⟩)
  have HB := component_coverlist_first ed P L (fun j=>B.center j.1) S rho hli hdis hP hpoints
    (fun j hj=>(hdata j hj).2.2)
  have HS : (∑ j∈P,rho j)=∑ j∈J,rho j := by
    unfold P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases H : 0<rho j
    · simp [H]
    · have H0 : rho j=0 := le_antisymm (le_of_not_gt H) (B.gainLiveResidual_nonneg keep t cover j)
      simp [H0]
  rw [HS,Finset.sum_div,Finset.sum_filter] at HB
  exact HB

#print axioms RetainedStarCatalogue.gainLiveResidual_forest_fee
end
end FKS
