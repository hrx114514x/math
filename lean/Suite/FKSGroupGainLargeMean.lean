import Suite.FKSGroupGainSevenShape
import Suite.FKSGroupGainSixActualTerminal

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- The exact data used to evaluate one orientation of a true graph
component, with its sampled cover and current tie choice. -/
theorem GainCleanComponent.actual_large_mean_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hmin : ∀ e,2 ≤ (ed e).card)
    (hshape : a.card+b.card ≤ (componentLinks ed a b).card ∨
      (a.card+b.card=(componentLinks ed a b).card+1 ∧
      (8≤a.card+b.card ∨ (a.card+b.card=7 ∧ ∃ e∈a∪b,3≤(ed e).card)))) :
    let ν := 2*((componentLinks ed a b).card:ℝ)-((a.card+b.card:ℕ):ℝ)
    ν/20000≤ν-((∑ e∈b,A.gainMeanOrdinary e)+
      (∑ e∈a,T.gainMeanOrdinary e)+K.residual C A T c+Q.residual C.symm T A d) := by
  classical
  dsimp only
  let R := K.residual C A T c+Q.residual C.symm T A d
  let ordinary (q : E⊕E) := q.elim (T.gainMeanOrdinary) (A.gainMeanOrdinary)
  let ranks (q : E⊕E) := q.elim (fun e=>(ed e).card) (fun e=>(ed e).card)
  let W := a.disjSum b
  let l := (componentLinks ed a b).card
  have hrank (e : E⊕E) (_ : e∈W) : 2≤ranks e := by cases e <;> exact hmin _
  have hOrd (e : E⊕E) (_ : e∈W) : ordinary e ≤ 1/3+starSurcharge (ranks e:ℝ) := by
    cases e with
    | inl e => exact T.gain_mean_ordinary_le_base e (hmin e)
    | inr e => exact A.gain_mean_ordinary_le_base e (hmin e)
  have hR₁ := C.actual_catalogue_forest_fee A T c ht hli K.B K.J K.keep K.cover
    K.pivots K.retained K.post_test K.chosen_cover
  have hR₂ := C.symm.actual_catalogue_forest_fee T A d hs hli Q.B Q.J Q.keep Q.cover
    Q.pivots Q.retained Q.post_test Q.chosen_cover
  change K.residual C A T c≤_ at hR₁
  change Q.residual C.symm T A d≤_ at hR₂
  have hR : R≤∑ e∈W,componentSideFee (ranks e) := by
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
    linarith only [hR₁,hR₂]
  have hForm : W.card≤l ∨ (W.card=l+1 ∧ (8≤W.card ∨ (W.card=7 ∧ ∃ z∈W,3≤ranks z))) := by
    dsimp only [W]
    rw [Finset.card_disjSum]
    rcases hshape with H|⟨H,H'|⟨H',e,he,heR⟩⟩
    · exact Or.inl H
    · exact Or.inr ⟨H,Or.inl H'⟩
    · refine Or.inr ⟨H,Or.inr ⟨H',?_⟩⟩
      rcases Finset.mem_union.mp he with HE|HE
      · exact ⟨Sum.inl e,Finset.inl_mem_disjSum.mpr HE,heR⟩
      · exact ⟨Sum.inr e,Finset.inr_mem_disjSum.mpr HE,heR⟩
  have HG := gain_large_component_margin W ranks ordinary R l hrank hOrd hR hForm
  dsimp only at HG
  change _≤_-( (∑ e∈a.disjSum b,e.elim (T.gainMeanOrdinary)
    (A.gainMeanOrdinary))+ R) at HG
  rw [gain_tagged_side_sum] at HG
  have HW : W.card=a.card+b.card := Finset.card_disjSum a b
  rw [HW] at HG
  unfold R l at HG
  linarith only [HG]

theorem GainCleanComponent.actual_seven_all_two_mean_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (h7 : a.card+b.card=7) (ha4 : a.card≤4) (hb4 : b.card≤4)
    (ha2 : ∀ e∈a,(ed e).card=2) (hb2 : ∀ e∈b,(ed e).card=2) :
    (1/3:ℝ)-14/60≤5-((∑ e∈b,A.gainMeanOrdinary e)+
      (∑ e∈a,T.gainMeanOrdinary e)+K.residual C A T c+Q.residual C.symm T A d) := by
  have HK := K.all_two_residual C A T c ht hli hb4 hb2
  have HQ := Q.all_two_residual C.symm T A d hs hli ha4 ha2
  have HC : (a.card:ℝ)+b.card=7 := by exact_mod_cast h7
  have HR₁ : (∑ e∈b,A.gainMeanOrdinary e)≤(b.card:ℝ)*(2/3) := by
    calc
      _ ≤ ∑ _e∈b,(2/3:ℝ) :=
        Finset.sum_le_sum (fun e he=>(A.gain_mean_ordinary_le_base e (hb2 e he).ge).trans (by rw [hb2 e he]; norm_num [componentBase,starSurcharge]))
      _ = _ := by simp [nsmul_eq_mul]
  have HR₂ : (∑ e∈a,T.gainMeanOrdinary e)≤(a.card:ℝ)*(2/3) := by
    calc
      _ ≤ ∑ _e∈a,(2/3:ℝ) :=
        Finset.sum_le_sum (fun e he=>(T.gain_mean_ordinary_le_base e (ha2 e he).ge).trans (by rw [ha2 e he]; norm_num [componentBase,starSurcharge]))
      _ = _ := by simp [nsmul_eq_mul]
  linarith only [HK,HQ,HC,HR₁,HR₂]

#print axioms GainCleanComponent.actual_large_mean_margin
end
end FKS
