import Suite.FKSGroupGainTripleFee
import Suite.FKSGroupGainPairActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1850000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

def GainCleanCostRow.sixFlag (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V) (K : GainCleanCostRow C A T c) : Prop :=
    ∃ j∈K.J,0<K.B.gainLiveResidual K.keep (gainHighProject (priceHigh h τ Finset.univ) t) K.cover j ∧
      (K.B.gainLiveLabels K.keep K.cover (fun _=>True) j).card=6

theorem GainCleanCostRow.actual_triple_fee
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V) (K : GainCleanCostRow C A T c) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (h3 : b.card=3) (hRank : ∀ e∈b,2  ≤  (ed e).card) :
    let R := K.residual C A T c
    let D := (∑ f∈b,rankPenalty (ed f).card)-R
    R  ≤  1/5 ∧ -(289:ℝ)/127008  ≤  D ∧
      (D<1/400  →  (∀ f∈b,(ed f).card=2) ∨
        ((∃ g∈b,(ed g).card=3 ∧ ∀ f∈b,f≠g  →  (ed f).card=2) ∧ K.sixFlag C A T c)) := by
  classical
  let H := priceHigh h τ Finset.univ
  let ed' (e : GainHighLabelType h τ) := ed e.1
  let b' := gainHighProject H b
  let t' := gainHighProject H t
  have hLI : LinearIndependent ℝ (fun e : GainHighLabelType h τ=>fun v : V=>incidence ed' v e) :=
    hli.comp _ Subtype.val_injective
  have HX := K.B.gain_live_residual_triple_fee K.keep t' b' K.cover K.J hLI
    C.projected_right_subset (C.projected_right_card.symm ▸ h3)
    (fun e he=>hRank e.1 ((gainHighProject_mem H b e).mp he))
    (fun j hj hAct e hLeaf hLab hK=>K.projected_cover_in_right C A T c ht j hj hAct e hLeaf hLab hK)
  dsimp only at HX ⊢
  have HSum : (∑ f∈b',rankPenalty (ed f.1).card)=∑ f∈b,rankPenalty (ed f).card := by
    unfold b' gainHighProject
    exact Finset.sum_subtype_of_mem (fun e : E=>rankPenalty (ed e).card)
      (fun _ he=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (C.right he)).2⟩)
  change _ ∧ -(289:ℝ)/127008  ≤  (∑ f∈b',rankPenalty (ed f.1).card)-_ ∧
    (((∑ f∈b',rankPenalty (ed f.1).card)-_)<1/400  →  _) at HX
  rw [HSum] at HX
  refine ⟨HX.1,HX.2.1,?_⟩
  intro h
  rcases HX.2.2 h with H2|⟨⟨g,hg,hg3,H2⟩,H6⟩
  · left
    intro f hf
    have Hp : f∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (C.right hf)).2⟩
    exact H2 ⟨f,Hp⟩ ((gainHighProject_mem H b ⟨f,Hp⟩).mpr hf)
  · right
    refine ⟨⟨g.1,(gainHighProject_mem H b g).mp hg,hg3,?_⟩,H6⟩
    intro f hf hfg
    have Hp : f∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (C.right hf)).2⟩
    exact H2 ⟨f,Hp⟩ ((gainHighProject_mem H b ⟨f,Hp⟩).mpr hf) (fun E=>hfg (congrArg Subtype.val E))

/-- A six flag in the exact clipped cost is promoted to six actual
retained nondeleted clients in the same clean component. -/
theorem GainCleanCostRow.actual_six_flag_geometry
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E → Option V) (K : GainCleanCostRow C A T c)
    (hSmall : ∀ e∈a,(ed e).card ≤ 3) (h6 : K.sixFlag C A T c) :
    ∃ L : GainLiveStar C A T c,L.live.card=6 := by
  classical
  obtain ⟨j,hj,hp,hN⟩ := h6
  obtain ⟨f,hf,hEq⟩ := K.pivots j hj
  let H := priceHigh h τ Finset.univ
  let B := K.B
  have Hactive := (B.gainLiveLow_rate K.keep (gainHighProject H t) K.cover j hp).1
  have hN' : ((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j K.keep)).card=6 := by
    rw [B.gainStarLive_card j K.keep]
    have HH : ((Finset.univ : Finset (GainHighLabelType h τ)).filter
      (fun e=>B.isLeaf e ∧ A.gainHighLabel c e=j.1 ∧ K.keep e))=
      B.gainLiveLabels K.keep K.cover (fun _=>True) j := by
      ext e
      rw [B.mem_gain_live_labels]
      simp
    rwa [HH]
  have hfB : Sum.inl f∈B.stars := hEq ▸ j.2
  have hJ : j=(⟨Sum.inl f,hfB⟩ : {c // c∈B.stars}) := Subtype.ext hEq
  have hS : (ed f.1).card<((B.star ⟨Sum.inl f,hfB⟩).two.subtype
    (fun e=>e∉B.gainStarDrop ⟨Sum.inl f,hfB⟩ K.keep)).card := by
    rw [←hJ,hN']
    exact (hSmall f.1 hf).trans_lt (by decide)
  obtain ⟨L,_,hLC⟩ := gain_catalogue_to_clean_live_star C A T c f hf B hfB
    (hEq ▸ Hactive) K.keep K.retained
    (fun e hLeaf hLab hK=>K.post_test j hj e hLeaf (hLab.trans hEq.symm) hK) hS
  rw [←hJ,hN'] at hLC
  exact ⟨L,hLC⟩

#print axioms GainCleanCostRow.actual_triple_fee
#print axioms GainCleanCostRow.actual_six_flag_geometry
end
end FKS
