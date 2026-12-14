import Suite.FKSGroupGainCleanLargeActual
import Suite.FKSGroupComponentResidualForest

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

/-- The robust restricted catalogue has no residual at all if one
opposing edge covers every surviving leaf. -/
theorem RetainedStarCatalogue.gainLiveResidual_single_cover
    (B : RetainedStarCatalogue ed label) (keep : E→Prop) (t : Finset E) (cover : E→E)
    (j : {c // c∈B.stars}) (g : E)
    (hCov : B.creditData.active t j.1 → ∀ e,B.isLeaf e→label e=j.1→keep e→cover e=g ∧ B.leaf e∈ed g) :
    B.gainLiveResidual keep t cover j=0 := by
  classical
  unfold RetainedStarCatalogue.gainLiveResidual
  split
  · rename_i hActive
    dsimp only
    split
    · rename_i hFour
      let drop := B.gainStarDrop j keep
      let S := (B.star j).gain_restrict_two drop hFour
      let rank (e : {e : {e : E // label e=j.1} // e∉drop}) : ℕ := (ed (cover e.1.1)).card
      let D := (B.gainAdaptiveDouble keep t j.1).isSome
      change S.localResidual rank D=0
      have Hs (e : {e : {e : E // label e=j.1} // e∉drop}) (he : e∈S.two) :
          cover e.1.1=g ∧ S.leaf e∈ed g := by
        have HL : e.1.1∈(((B.star j).two.subtype (fun e=>e∉B.gainStarDrop j keep)).image (fun e=>e.1.1)) :=
          Finset.mem_image.mpr ⟨e,he,rfl⟩
        rw [B.gainStarLive_image] at HL
        obtain ⟨_,hLeaf,hLab,hK⟩ := Finset.mem_filter.mp HL
        have H := hCov hActive e.1.1 hLeaf hLab hK
        have Heq : B.leaf e.1.1=S.leaf e := by
          change B.leaf e.1.1=(B.star j).leaf e.1
          obtain ⟨e,hne⟩ := e
          obtain ⟨e,heL⟩ := e
          obtain ⟨l,hl⟩ := j
          change label e=l at heL
          subst l
          simp [RetainedStarCatalogue.leaf,hl]
        exact ⟨H.1,Heq ▸ H.2⟩
      rw [S.localResidual_congr_two rank (fun _=>(ed g).card) D
        (fun e he=>by change (ed (cover e.1.1)).card=(ed g).card; rw [(Hs e he).1])]
      exact S.localResidual_single_cover ed g (fun e he=>(Hs e he).2) D
    · rfl
  · rfl

variable {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- When the actual clean graph's other side is a singleton, all paid
non-deleted catalogue residuals vanish, regardless of tie choice. -/
theorem GainCleanCostRow.actual_single_cover_zero
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (K : GainCleanCostRow C A T c) (ht : Matching ed t)
    (hB : b.card=1) : K.residual C A T c=0 := by
  classical
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hB
  have HG : g∈b := by rw [hg]; simp
  have H : g∈priceHigh h τ Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (C.right HG)).2⟩
  let g' : GainHighLabelType h τ := ⟨g,H⟩
  unfold GainCleanCostRow.residual
  apply Finset.sum_eq_zero
  intro j hj
  apply K.B.gainLiveResidual_single_cover K.keep _ K.cover j g'
  intro hA e hLeaf hLab hK
  obtain ⟨f,hfa,heq⟩ := K.pivots j hj
  have Hcov := K.chosen_cover e hLeaf hK (hLab.symm ▸ hA)
  have HC := gain_catalogue_cover_in_component C A T c f e hfa K.B ht (heq ▸ hA)
    hLeaf (hLab.trans heq) (K.retained e hK).1 (K.retained e hK).2
    (K.post_test j hj e hLeaf hLab hK) (K.cover e) Hcov.1 Hcov.2
  have HC' : (K.cover e).1=g := Finset.mem_singleton.mp (hg ▸ HC)
  refine ⟨Subtype.ext HC',?_⟩
  change K.B.leaf e∈ed g
  have HH := Hcov.2
  rwa [HC'] at HH

#print axioms GainCleanCostRow.actual_single_cover_zero
end
end FKS
