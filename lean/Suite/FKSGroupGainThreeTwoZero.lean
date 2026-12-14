import Suite.FKSGroupGainProfileCounts

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

/-- Three actual two-edge coverers cannot pay any pure clipped residual.
A positive four-leaf remainder would collide in one real coverer,
activating the verified adaptive double flag and making that residual 0. -/
theorem RetainedStarCatalogue.gain_live_residual_three_twos_zero
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t side : Finset E) (cover : E→E)
    (j : {c // c∈B.stars}) (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hSide : side⊆t) (h3 : side.card≤3) (h2 : ∀ f∈side,(ed f).card=2)
    (hCov : B.creditData.active t j.1→∀ e,B.isLeaf e→label e=j.1→keep e→cover e∈side ∧ B.leaf e∈ed (cover e)) :
    B.gainLiveResidual keep t cover j=0 := by
  classical
  by_contra hNZ
  have hp := lt_of_le_of_ne (B.gainLiveResidual_nonneg keep t cover j) (Ne.symm hNZ)
  have hA := (B.gainLiveLow_rate keep t cover j hp).1
  let L := B.gainLiveLabels keep cover (fun _=>True) j
  have Hmax := (B.gain_live_labels_capacity keep t side cover j (fun _=>True)
    hli hA hSide (hCov hA)).2 (fun f hf=>h2 f ((mem_gainSideByTest ..).mp hf).1)
  change L.card≤(gainSideByTest side (fun _=>True)).card+1 at Hmax
  simp only [gainSideByTest,Finset.filter_True] at Hmax
  have Hmin := (B.gainLiveResidual_profile keep t cover j hp).1
  change 4≤L.card at Hmin
  have hL4 : L.card=4 := by omega
  have hLC (e : E) (he : e∈L) : B.isLeaf e ∧ label e=j.1 ∧ keep e := by
    obtain ⟨hE,hLab,hK,_⟩ := (B.mem_gain_live_labels ..).mp he
    exact ⟨hE,hLab,hK⟩
  have hLForm (e : E) (he : e∈L) : ed e={B.center j.1,B.leaf e} := by
    have H := (B.leaf_form e (hLC e he).1).2
    rw [(hLC e he).2.1] at H
    exact H.symm
  have hCover (e : E) (he : e∈L) : cover e∈side ∧ B.leaf e∈ed (cover e) :=
    hCov hA e (hLC e he).1 (hLC e he).2.1 (hLC e he).2.2
  have hN : ¬Set.InjOn cover (L : Set E) := by
    intro H
    have HG : L.image cover⊆side := fun e he=>by
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      exact (hCover f hf).1
    have HC := Finset.card_le_card HG
    rw [Finset.card_image_of_injOn H] at HC
    omega
  have hPair : ∃ e∈L,∃ f∈L,e≠f ∧ cover e=cover f := by
    by_contra H
    exact hN (fun e he f hf h=>by
      by_contra hne
      exact H ⟨e,he,f,hf,hne,h⟩)
  obtain ⟨e,he,f,hf,hef,hEq⟩ := hPair
  have hNeLeaf : B.leaf e≠B.leaf f := by
    intro H
    apply hef
    apply hli.injective
    funext v
    simp [incidence,hLForm e he,hLForm f hf,H]
  have HL4 : ((Finset.univ : Finset E).filter (fun e=>B.isLeaf e ∧ label e=j.1 ∧ keep e)).card=4 := by
    have HH : ((Finset.univ : Finset E).filter (fun e=>B.isLeaf e ∧ label e=j.1 ∧ keep e))=L := by
      ext e
      change _ ↔ e∈B.gainLiveLabels keep cover (fun _=>True) j
      rw [B.mem_gain_live_labels]
      simp
    rwa [HH]
  have HD : (B.gainAdaptiveDouble keep t j.1).isSome=true := by
    apply (B.gainAdaptiveDouble_iff keep t j.1).mpr
    refine ⟨cover e,?_,hSide (hCover e he).1,h2 _ (hCover e he).1,e,f,(hLC e he).1,(hLC f hf).1,
      (hLC e he).2.1,(hLC f hf).2.1,(hLC e he).2.2,(hLC f hf).2.2,
      (hCover e he).2,hEq.symm ▸ (hCover f hf).2,hNeLeaf⟩
    exact HL4
  have HE : ((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).card=4 := by
    rw [B.gainStarLive_card j keep]
    exact HL4
  have hFour : 4≤((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).card := HE.ge
  unfold RetainedStarCatalogue.gainLiveResidual at hp
  rw [if_pos hA,dif_pos hFour] at hp
  have HS : ((B.star j).gain_restrict_two (B.gainStarDrop j keep) hFour).two.card=4 := HE
  rw [ActualStarPartition.localResidual,if_pos HS,fourChoice,if_pos (Or.inl HD)] at hp
  exact (lt_irrefl 0) hp

#print axioms RetainedStarCatalogue.gain_live_residual_three_twos_zero
end
end FKS
