import Suite.FKSGroupGainAllTwoFee

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem GainCleanCostRow.all_two_residual
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (K : GainCleanCostRow C A T c) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (h4 : b.card≤4) (h2 : ∀ e∈b,(ed e).card=2) :
    K.residual C A T c≤2*(b.card:ℝ)/60 := by
  classical
  let H := priceHigh h τ Finset.univ
  let ed' (e : GainHighLabelType h τ) := ed e.1
  let b' := gainHighProject H b
  let t' := gainHighProject H t
  have hb (e : E) (he : e∈b) : e∈H :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (C.right he)).2⟩
  have hbC : b'.card=b.card := by
    have HH := Finset.sum_subtype_of_mem (f:=fun _ : E => (1:ℕ)) hb
    exact_mod_cast (by simpa [b',gainHighProject] using HH : b'.card=b.card)
  have hLI : LinearIndependent ℝ (fun e : GainHighLabelType h τ=>fun v : V=>incidence ed' v e) :=
    hli.comp _ Subtype.val_injective
  have hsub : b'⊆t' := fun e he => (gainHighProject_mem H t e).mpr
    (Finset.mem_filter.mp (C.right ((gainHighProject_mem H b e).mp he))).1
  have H := K.B.gainLiveResidual_all_two_fee K.keep t' b' K.cover K.J hLI hsub
    (hbC.symm ▸ h4) (fun e he=>h2 e.1 ((gainHighProject_mem H b e).mp he)) ?_
  · rw [hbC] at H
    exact H
  · intro j hj hActive e hLeaf hLab hK
    obtain ⟨f,hfa,heq⟩ := K.pivots j hj
    have E1 : A.gainHighLabel c e=Sum.inl f := hLab.trans heq
    have HCov := K.chosen_cover e hLeaf hK (hLab.symm ▸ hActive)
    have HC := gain_catalogue_cover_in_component C A T c f e hfa K.B ht (heq ▸ hActive)
      hLeaf E1 (K.retained e hK).1 (K.retained e hK).2 (K.post_test j hj e hLeaf hLab hK) (K.cover e) HCov.1 HCov.2
    exact ⟨(gainHighProject_mem H b (K.cover e)).mpr HC,HCov.2⟩

/-- For an actual seven-vertex all-two tree with sides 3 and 4, the
two punctured catalogue residuals cost at most 14/60. The ordinary
part can be pessimistically charged 2/3 per vertex. -/
theorem GainCleanComponent.actual_seven_all_two_margin
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainCleanCostRow C A T c) (Q : GainCleanCostRow C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (h7 : a.card+b.card=7) (ha4 : a.card≤4) (hb4 : b.card≤4)
    (ha2 : ∀ e∈a,(ed e).card=2) (hb2 : ∀ e∈b,(ed e).card=2) :
    (1/3:ℝ)-14/60≤5-((∑ e∈b,gainRobustOrdinary ed (A.kept c) e)+
      (∑ e∈a,gainRobustOrdinary ed (T.kept d) e)+K.residual C A T c+Q.residual C.symm T A d) := by
  have HK := K.all_two_residual C A T c ht hli hb4 hb2
  have HQ := Q.all_two_residual C.symm T A d hs hli ha4 ha2
  have HC : (a.card:ℝ)+b.card=7 := by exact_mod_cast h7
  have HR₁ : (∑ e∈b,gainRobustOrdinary ed (A.kept c) e)≤(b.card:ℝ)*(2/3) := by
    calc
      _ ≤ ∑ _e∈b,(2/3:ℝ) :=
        Finset.sum_le_sum (fun e he=>gain_ordinary_robust_le_two_thirds ed _ e (hb2 e he).ge)
      _ = _ := by simp [nsmul_eq_mul]
  have HR₂ : (∑ e∈a,gainRobustOrdinary ed (T.kept d) e)≤(a.card:ℝ)*(2/3) := by
    calc
      _ ≤ ∑ _e∈a,(2/3:ℝ) :=
        Finset.sum_le_sum (fun e he=>gain_ordinary_robust_le_two_thirds ed _ e (ha2 e he).ge)
      _ = _ := by simp [nsmul_eq_mul]
  linarith only [HK,HQ,HC,HR₁,HR₂]

#print axioms GainCleanComponent.actual_seven_all_two_margin
end
end FKS
