import Suite.FKSGroupGainSixActualTerminal
import Suite.FKSGroupGainCleanTwoGeometry
import Suite.FKSGroupGainSmallTreeActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1950000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem TolerantSamplingDraw.gain_tied_ordinary_rank_bound
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (e : E) (he : 2 ≤ (ed e).card)
    (hT : A.isTied e) :
    A.gainMeanOrdinary e ≤ componentBase (ed e).card*(((ed e).card:ℝ)/(↑(ed e).card+1)) := by
  have HE := A.gain_tied_fee_exact e hT
  change A.gainMeanOrdinary e=_ at HE
  let j := (ed (A.shortest (A.pivot e))).card
  let k := (ed e).card
  have hMem : e∈A.ties (A.pivot e) := Finset.mem_filter.mpr ⟨hT.1.1,rfl,hT⟩
  have H := (A.shortest_spec _ _ hMem).2
  have hJ : (j:ℝ) ≤ k := by exact_mod_cast H
  have HF : (j:ℝ)/(j+1) ≤ (k:ℝ)/(k+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hJ]
  rw [linearSurcharge,star_card_surcharge ((by decide : 1 ≤ 2).trans he)] at HE
  change A.gainMeanOrdinary e=componentBase k*((j:ℝ)/(j+1)) at HE
  rw [HE]
  exact mul_le_mul_of_nonneg_left HF ((by norm_num : (0:ℝ) ≤ 1/3).trans (componentBase_ge _ he))

theorem GainCleanComponent.actual_six_weak_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E → Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t) (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2 ≤ (ed e).card) (h6 : a.card+b.card=6)
    (hStrict : (∃ e∈a,T.isStrict e) ∨ (∃ e∈b,A.isStrict e) ∨
      (a.card=2 ∧ ∀ e∈a,T.isTied e) ∨ (b.card=2 ∧ ∀ e∈b,A.isTied e)) :
    let cost := (∑ e∈a,T.gainMeanOrdinary e)+(∑ e∈b,A.gainMeanOrdinary e)+
      K.residual C A T c+Q.residual C.symm T A d
    (4:ℝ)/20000 ≤ 4-cost := by
  classical
  dsimp only
  let R := K.residual C A T c+Q.residual C.symm T A d
  let ordinary (q : E⊕E) := q.elim T.gainMeanOrdinary A.gainMeanOrdinary
  let ranks (q : E⊕E) := q.elim (fun e=>(ed e).card) (fun e=>(ed e).card)
  let W := a.disjSum b
  have hW : W.card=6 := by dsimp only [W]; rw [Finset.card_disjSum,h6]
  have hRank (q : E⊕E) (_ : q∈W) : 2 ≤ ranks q := by cases q <;> exact hmin _
  have hOrd (q : E⊕E) (_ : q∈W) : ordinary q ≤ componentBase (ranks q) := by
    cases q with
    | inl e => exact T.gain_mean_ordinary_le_base e (hmin e)
    | inr e => exact A.gain_mean_ordinary_le_base e (hmin e)
  have hK := C.actual_catalogue_forest_fee A T c ht hli K.B K.J K.keep K.cover K.pivots K.retained K.post_test K.chosen_cover
  have hQ := C.symm.actual_catalogue_forest_fee T A d hs hli Q.B Q.J Q.keep Q.cover Q.pivots Q.retained Q.post_test Q.chosen_cover
  change K.residual C A T c ≤ _ at hK
  change Q.residual C.symm T A d ≤ _ at hQ
  have hRes : R ≤ ∑ e∈W,componentSideFee (ranks e) := by
    have HE : (∑ e∈W,componentSideFee (ranks e))=
        (∑ e∈a,componentSideFee (ed e).card)+(∑ e∈b,componentSideFee (ed e).card) := by
      calc
        _ = ∑ e∈a.disjSum b,e.elim (fun e=>componentSideFee (ed e).card)
            (fun e=>componentSideFee (ed e).card) := by
          apply Finset.sum_congr rfl
          intro e _
          cases e <;> rfl
        _ = _ := gain_tagged_side_sum _ _ a b
    rw [HE]
    unfold R
    linarith only [hK,hQ]
  have HS : (4:ℝ)/20000 ≤ 4-((∑ e∈W,ordinary e)+R) := by
    rcases hStrict with ⟨e,he,hE⟩|⟨e,he,hE⟩|⟨hA,hT⟩|⟨hB,hT⟩
    · have H := gain_six_vertices_one_strict W ranks ordinary R hW hRank hOrd hRes (.inl e)
        (Finset.inl_mem_disjSum.mpr he) (le_of_eq (T.gain_mean_ordinary_strict e hE))
      norm_num at H ⊢
      linarith only [H]
    · have H := gain_six_vertices_one_strict W ranks ordinary R hW hRank hOrd hRes (.inr e)
        (Finset.inr_mem_disjSum.mpr he) (le_of_eq (A.gain_mean_ordinary_strict e hE))
      norm_num at H ⊢
      linarith only [H]
    · obtain ⟨e,f,hef,hE⟩ := Finset.card_eq_two.mp hA
      have he : e∈a := by simp [hE]
      have hf : f∈a := by simp [hE]
      have H := gain_six_vertices_two_ties W ranks ordinary R hW hRank hOrd hRes (.inl e) (.inl f)
        (Finset.inl_mem_disjSum.mpr he) (Finset.inl_mem_disjSum.mpr hf)
        (fun H=>hef (Sum.inl.inj H)) ?_
      · norm_num at H ⊢
        linarith only [H]
      · intro w hw
        rcases (by simpa using hw : w=Sum.inl e∨w=Sum.inl f) with rfl|rfl
        · exact T.gain_tied_ordinary_rank_bound e (hmin e) (hT e he)
        · exact T.gain_tied_ordinary_rank_bound f (hmin f) (hT f hf)
    · obtain ⟨e,f,hef,hE⟩ := Finset.card_eq_two.mp hB
      have he : e∈b := by simp [hE]
      have hf : f∈b := by simp [hE]
      have H := gain_six_vertices_two_ties W ranks ordinary R hW hRank hOrd hRes (.inr e) (.inr f)
        (Finset.inr_mem_disjSum.mpr he) (Finset.inr_mem_disjSum.mpr hf)
        (fun H=>hef (Sum.inr.inj H)) ?_
      · norm_num at H ⊢
        linarith only [H]
      · intro w hw
        rcases (by simpa using hw : w=Sum.inr e∨w=Sum.inr f) with rfl|rfl
        · exact A.gain_tied_ordinary_rank_bound e (hmin e) (hT e he)
        · exact A.gain_tied_ordinary_rank_bound f (hmin f) (hT f hf)
  change _ ≤ 4-((∑ e∈a.disjSum b,e.elim T.gainMeanOrdinary A.gainMeanOrdinary)+R) at HS
  rw [gain_tagged_side_sum] at HS
  unfold R at HS
  linarith only [HS]

#print axioms GainCleanComponent.actual_six_weak_margin
end
end FKS
