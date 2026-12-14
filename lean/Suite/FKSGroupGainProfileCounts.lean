import Suite.FKSGroupGainForestFee
import Suite.FKSRetainBudgetSideTriples

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E → Finset V} {label : E → C}

def gainSideByTest (S : Finset E) (test : E→Prop) : Finset E := S.filter test

theorem mem_gainSideByTest (S : Finset E) (test : E→Prop) (e : E) :
    e∈gainSideByTest S test↔e∈S ∧ test e := by
  unfold gainSideByTest
  exact Finset.mem_filter

def RetainedStarCatalogue.gainLiveLabels (B : RetainedStarCatalogue ed label)
    (keep : E → Prop) (cover : E → E) (test : E → Prop) (j : {c // c∈B.stars}) : Finset E :=
  Finset.univ.filter (fun e=>B.isLeaf e ∧ label e=j.1 ∧ keep e ∧ test (cover e))

theorem RetainedStarCatalogue.mem_gain_live_labels (B : RetainedStarCatalogue ed label)
    (keep : E→Prop) (cover : E→E) (test : E→Prop) (j : {c // c∈B.stars}) (e : E) :
    e∈B.gainLiveLabels keep cover test j↔B.isLeaf e ∧ label e=j.1 ∧ keep e ∧ test (cover e) := by
  unfold RetainedStarCatalogue.gainLiveLabels
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem RetainedStarCatalogue.gain_live_labels_card
    (B : RetainedStarCatalogue ed label) (keep : E → Prop) (cover : E → E) (test : E → Prop)
    (j : {c // c∈B.stars}) :
    (B.gainLiveLabels keep cover test j).card =
      (((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).filter (fun e=>test (cover e.1.1))).card := by
  classical
  let U := (B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)
  let F := U.filter (fun e=>test (cover e.1.1))
  have HE : F.image (fun e=>e.1.1)=B.gainLiveLabels keep cover test j := by
    ext e
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
      have Hu : f.1.1∈U.image (fun e=>e.1.1) :=
        Finset.mem_image.mpr ⟨f,(Finset.mem_filter.mp hf).1,rfl⟩
      dsimp only [U] at Hu
      rw [B.gainStarLive_image] at Hu
      obtain ⟨_,hL,hN,hK⟩ := Finset.mem_filter.mp Hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL,hN,hK,(Finset.mem_filter.mp hf).2⟩
    · intro h
      obtain ⟨_,hL,hN,hK,hT⟩ := Finset.mem_filter.mp h
      have HU : e∈U.image (fun e=>e.1.1) := by
        dsimp only [U]
        rw [B.gainStarLive_image]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL,hN,hK⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp HU
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hT⟩,rfl⟩
  rw [← HE,Finset.card_image_of_injective _ (fun _ _ h=>Subtype.ext (Subtype.ext h))]

theorem RetainedStarCatalogue.gainLiveResidual_profile
    (B : RetainedStarCatalogue ed label) (keep : E → Prop) (t : Finset E) (cover : E → E)
    (j : {c // c∈B.stars}) (hp : 0<B.gainLiveResidual keep t cover j) :
    let n := (B.gainLiveLabels keep cover (fun _=>True) j).card
    let m := (B.gainLiveLabels keep cover (fun f=>(ed f).card<5) j).card
    let q := (B.gainLiveLabels keep cover (fun f=>(ed f).card=2) j).card
    let r := B.gainLiveResidual keep t cover j
    4 ≤ n ∧ 4 ≤ m ∧ (n=4 → r ≤ 1/160) ∧ (5 ≤ n → r ≤ clippedLeafResidual m ∧ r ≤ coverlistR n q) := by
  dsimp only
  let drop := B.gainStarDrop j keep
  let live := (B.star j).two.subtype (fun e=>e∉drop)
  have hA := (B.gainLiveLow_rate keep t cover j hp).1
  have hFour : 4 ≤ live.card := by
    by_cases HFour : 4 ≤ live.card
    · exact HFour
    · unfold RetainedStarCatalogue.gainLiveResidual at hp
      rw [if_pos hA] at hp
      have Hn : ¬4 ≤ ((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).card := HFour
      rw [dif_neg Hn] at hp
      exact (lt_irrefl 0 hp).elim
  let S := (B.star j).gain_restrict_two drop hFour
  let rank (e : {e : {e : E // label e=j.1} // e∉drop}) : ℕ := (ed (cover e.1.1)).card
  let D := (B.gainAdaptiveDouble keep t j.1).isSome
  have HE : B.gainLiveResidual keep t cover j=S.localResidual rank D := by
    unfold RetainedStarCatalogue.gainLiveResidual
    rw [if_pos hA]
    have H' : 4 ≤ ((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).card := hFour
    rw [dif_pos H']
  have HN : (B.gainLiveLabels keep cover (fun _=>True) j).card=live.card := by
    dsimp only [live]
    rw [B.gainStarLive_card j keep]
    congr 1
    ext e
    simp [RetainedStarCatalogue.gainLiveLabels]
  rw [HN,B.gain_live_labels_card keep cover (fun f=>(ed f).card<5),
    B.gain_live_labels_card keep cover (fun f=>(ed f).card=2),HE]
  have HM (d : DecidablePred (fun e : {e : {e : E // label e=j.1} // e∉drop} => rank e<5)) :
      (@Finset.filter _ (fun e=>rank e<5) d live).card=(S.two.filter (fun e=>rank e<5)).card := by
    congr 1
  have HQ (d : DecidablePred (fun e : {e : {e : E // label e=j.1} // e∉drop} => rank e=2)) :
      (@Finset.filter _ (fun e=>rank e=2) d live).card=(S.two.filter (fun e=>rank e=2)).card := by
    congr 1
  rw [HM _,HQ _]
  have HS : live.card=S.two.card := rfl
  rw [HS]
  have HP := S.localResidual_forest_rate rank D (HE ▸ hp)
  refine ⟨hFour,?_,?_,?_⟩
  · convert HP.1 using 2 <;> congr 1
  · intro h4
    unfold ActualStarPartition.localResidual
    rw [if_pos h4]
    unfold fourChoice
    split <;> norm_num
  · intro h5
    unfold ActualStarPartition.localResidual
    rw [if_neg (show S.two.card≠4 by omega)]
    let p := coverlistR S.two.card (S.two.filter (fun e=>rank e=2)).card
    let q := clippedLeafResidual (S.two.filter (fun e=>rank e<5)).card
    constructor
    · convert min_le_right p q using 2 <;> congr 1 <;> ext e <;> simp only [Finset.mem_filter]
    · convert min_le_left p q using 2 <;> congr 1 <;> ext e <;> simp only [Finset.mem_filter]

/-- Every surviving leaf with selected covering type costs one
different ground point of the selected covering family. The stronger
all-two bound counts its original columns as well. -/
theorem RetainedStarCatalogue.gain_live_labels_capacity
    (B : RetainedStarCatalogue ed label) (keep : E → Prop) (t side : Finset E) (cover : E → E)
    (j : {c // c∈B.stars}) (test : E → Prop)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hAct : B.creditData.active t j.1) (hSide : side⊆t)
    (hCov : ∀ e,B.isLeaf e → label e=j.1 → keep e → cover e∈side ∧ B.leaf e∈ed (cover e)) :
    let L := B.gainLiveLabels keep cover test j
    let Q := gainSideByTest side test
    L.card ≤ ∑ f∈Q,(ed f).card ∧
      ((∀ f∈Q,(ed f).card=2) → L.card ≤ Q.card+1) := by
  classical
  dsimp only
  let L := B.gainLiveLabels keep cover test j
  let Q := gainSideByTest side test
  have hLP (e : E) (he : e∈L) :
      B.isLeaf e ∧ label e=j.1 ∧ cover e∈Q ∧ B.leaf e∈ed (cover e) := by
    obtain ⟨_,hL,hE,hK,hT⟩ := Finset.mem_filter.mp he
    have H := hCov e hL hE hK
    exact ⟨hL,hE,(mem_gainSideByTest side test _).mpr ⟨H.1,hT⟩,H.2⟩
  have hForm (e : E) (he : e∈L) : ed e={B.center j.1,B.leaf e} := by
    have H := (B.leaf_form e (hLP e he).1).2
    rw [(hLP e he).2.1] at H
    exact H.symm
  have hInj : Set.InjOn B.leaf (L : Set E) := by
    intro e he f hf H
    apply hli.injective
    funext v
    simp [incidence,hForm e he,hForm f hf,H]
  have hSubset : L.image B.leaf⊆Q.biUnion ed := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨cover e,(hLP e he).2.2.1,(hLP e he).2.2.2⟩
  refine ⟨?_,?_⟩
  · have HH := (Finset.card_le_card hSubset).trans Finset.card_biUnion_le
    rwa [Finset.card_image_of_injOn hInj] at HH
  · intro hTwo
    refine component_two_cover_leaf_count ed (B.center j.1) Q L hli ?_ hTwo ?_
    · apply Finset.disjoint_left.mpr
      intro e heQ heL
      exact (hAct e (hSide ((mem_gainSideByTest side test e).mp heQ).1)).1 (hLP e heL).2.1
    · intro e he v hv
      rw [hForm e he] at hv
      rcases (by simpa using hv : v=B.center j.1∨v=B.leaf e) with rfl|rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hSubset (Finset.mem_image.mpr ⟨e,he,rfl⟩))

#print axioms RetainedStarCatalogue.gainLiveResidual_profile
#print axioms RetainedStarCatalogue.gain_live_labels_capacity
end
end FKS
