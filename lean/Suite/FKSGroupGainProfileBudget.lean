import Suite.FKSGroupGainProfileCounts

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1850000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

theorem RetainedStarCatalogue.gain_actual_live_profile_budget
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t side : Finset E) (cover : E→E)
    (J : Finset {c // c∈B.stars})
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e)) (hSide : side⊆t)
    (hCov : ∀ j∈J,B.creditData.active t j.1→∀ e,B.isLeaf e→label e=j.1→keep e→
      cover e∈side ∧ B.leaf e∈ed (cover e)) :
    let P := J.filter (fun j=>0<B.gainLiveResidual keep t cover j)
    let N := fun j=>(B.gainLiveLabels keep cover (fun _=>True) j).card
    let M := fun j=>(B.gainLiveLabels keep cover (fun f=>(ed f).card<5) j).card
    let Q := fun j=>(B.gainLiveLabels keep cover (fun f=>(ed f).card=2) j).card
    let lo := gainSideByTest side (fun f=>(ed f).card<5)
    let tw := gainSideByTest side (fun f=>(ed f).card=2)
    let ot := gainSideByTest side (fun f=>(ed f).card≠2)
    (∑ j∈P,(M j-1))≤∑ f∈lo,(ed f).card ∧
      (∀ j∈P,M j≤∑ f∈lo,(ed f).card) ∧
      (∀ j∈P,Q j≤2*tw.card ∧ Q j≤tw.card+1 ∧ N j≤Q j+∑ f∈ot,(ed f).card) ∧
      ((∀ f∈side,(ed f).card≤4) → ∀ j∈P,N j=M j) := by
  classical
  dsimp only
  let cost := B.gainLiveResidual keep t cover
  let P := J.filter (fun j=>0<cost j)
  let N := fun j=>(B.gainLiveLabels keep cover (fun _=>True) j).card
  let L := B.gainLiveLabels keep cover (fun f=>(ed f).card<5)
  let M := fun j=>(L j).card
  let Q := fun j=>(B.gainLiveLabels keep cover (fun f=>(ed f).card=2) j).card
  let lo := gainSideByTest side (fun f=>(ed f).card<5)
  let tw := gainSideByTest side (fun f=>(ed f).card=2)
  let ot := gainSideByTest side (fun f=>(ed f).card≠2)
  let center (j : {c // c∈B.stars}) := B.center j.1
  have hAct (j : {c // c∈B.stars}) (hj : j∈P) :=
    (B.gainLiveLow_rate keep t cover j (Finset.mem_filter.mp hj).2).1
  have HC (j : {c // c∈B.stars}) (hj : j∈P) := hCov j (Finset.mem_filter.mp hj).1 (hAct j hj)
  have hSize (j : {c // c∈B.stars}) (hj : j∈P) : (L j).Nonempty := by
    have h := (B.gainLiveResidual_profile keep t cover j (Finset.mem_filter.mp hj).2).2.1
    change 4≤(L j).card at h
    exact Finset.card_pos.mp (by omega)
  have hDis : P.toSet.PairwiseDisjoint L := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact hne (Subtype.ext (((B.mem_gain_live_labels ..).mp he).2.1.symm.trans ((B.mem_gain_live_labels ..).mp hf).2.1))
  have hPoints (j : {c // c∈B.stars}) (hj : j∈P) (e : E) (he : e∈L j) :
      ed e⊆insert (center j) (lo.biUnion ed) := by
    obtain ⟨hLeaf,hLabel,hKeep,hRank⟩ := (B.mem_gain_live_labels ..).mp he
    have HB := HC j hj e hLeaf hLabel hKeep
    have HF := (B.leaf_form e hLeaf).2
    rw [hLabel] at HF
    intro v hv
    rw [← HF] at hv
    rcases (by simpa [center] using hv : v=center j∨v=B.leaf e) with rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨cover e,(mem_gainSideByTest ..).mpr ⟨HB.1,hRank⟩,HB.2⟩)
  refine ⟨component_pseudoforest_budget ed P L center lo hli hDis hSize hPoints,?_,?_,?_⟩
  · intro j hj
    have H := (B.gain_live_labels_capacity keep t side cover j
      (fun f=>(ed f).card<5) hli (hAct j hj) hSide (HC j hj)).1
    simpa [lo,Nat.lt_succ_iff] using H
  · intro j hj
    have H := B.gain_live_labels_capacity keep t side cover j
      (fun f=>(ed f).card=2) hli (hAct j hj) hSide (HC j hj)
    have H₂ := B.gain_live_labels_capacity keep t side cover j
      (fun f=>(ed f).card≠2) hli (hAct j hj) hSide (HC j hj)
    have Htw (f : E) (hf : f∈tw) : (ed f).card=2 := ((mem_gainSideByTest ..).mp hf).2
    have hTws : (∑ f∈tw,(ed f).card)=2*tw.card := by
      calc
        _ = ∑ _f∈tw,(2:ℕ) := Finset.sum_congr rfl Htw
        _ = _ := by simp [nsmul_eq_mul,Nat.mul_comm]
    have HT₁ : Q j≤2*tw.card := by rw [← hTws]; exact H.1
    have HT₂ := H.2 Htw
    let U := B.gainLiveLabels keep cover (fun _=>True) j
    let T := B.gainLiveLabels keep cover (fun f=>(ed f).card=2) j
    let F := B.gainLiveLabels keep cover (fun f=>(ed f).card≠2) j
    have Htf : T=U.filter (fun e=>(ed (cover e)).card=2) := by
      ext e
      simp [T,U,RetainedStarCatalogue.gainLiveLabels,Finset.filter_filter,and_assoc]
    have Hff : F=U.filter (fun e=>¬(ed (cover e)).card=2) := by
      ext e
      simp [F,U,RetainedStarCatalogue.gainLiveLabels,Finset.filter_filter,and_assoc]
    have HE : T.card+F.card=U.card := by rw [Htf,Hff,Finset.filter_card_add_filter_neg_card_eq_card]
    refine ⟨HT₁,HT₂,?_⟩
    change U.card≤T.card+_
    rw [← HE]
    exact add_le_add_left H₂.1 _
  · intro hLow j hj
    congr 1
    ext e
    constructor
    · intro he
      obtain ⟨hL,hE,hK,_⟩ := (B.mem_gain_live_labels ..).mp he
      have H := hLow (cover e) (HC j hj e hL hE hK).1
      exact (B.mem_gain_live_labels ..).mpr ⟨hL,hE,hK,by omega⟩
    · intro he
      obtain ⟨hL,hE,hK,_⟩ := (B.mem_gain_live_labels ..).mp he
      exact (B.mem_gain_live_labels ..).mpr ⟨hL,hE,hK,trivial⟩

#print axioms RetainedStarCatalogue.gain_actual_live_profile_budget
end
end FKS
