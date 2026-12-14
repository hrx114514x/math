import Suite.FKSGroupGainCleanLargeActual
import Suite.FKSGroupGainPairFee

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1550000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

theorem GainCleanComponent.projected_right_card
    (C : GainCleanComponent ed h τ σ s t a b) :
    (gainHighProject (priceHigh h τ Finset.univ) b).card=b.card := by
  classical
  have hb (e : E) (he : e∈b) : e∈priceHigh h τ Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (C.right he)).2⟩
  have HH := Finset.sum_subtype_of_mem (f:=fun _ : E => (1:ℕ)) hb
  simpa [gainHighProject] using HH

theorem GainCleanComponent.projected_right_subset
    (C : GainCleanComponent ed h τ σ s t a b) :
    gainHighProject (priceHigh h τ Finset.univ) b⊆gainHighProject (priceHigh h τ Finset.univ) t :=
  fun e he=>(gainHighProject_mem _ _ e).mpr
    (Finset.mem_filter.mp (C.right ((gainHighProject_mem _ _ e).mp he))).1

theorem GainCleanCostRow.projected_cover_in_right
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (K : GainCleanCostRow C A T c) (ht : Matching ed t)
    (j : {k // k∈K.B.stars}) (hj : j∈K.J)
    (hAct : K.B.creditData.active (gainHighProject (priceHigh h τ Finset.univ) t) j.1)
    (e : GainHighLabelType h τ) (hLeaf : K.B.isLeaf e) (hLab : A.gainHighLabel c e=j.1) (hK : K.keep e) :
    K.cover e∈gainHighProject (priceHigh h τ Finset.univ) b ∧ K.B.leaf e∈ed (K.cover e).1 := by
  obtain ⟨f,hfa,heq⟩ := K.pivots j hj
  have E1 : A.gainHighLabel c e=Sum.inl f := hLab.trans heq
  have HCov := K.chosen_cover e hLeaf hK (hLab.symm ▸ hAct)
  have HC := gain_catalogue_cover_in_component C A T c f e hfa K.B ht (heq ▸ hAct)
    hLeaf E1 (K.retained e hK).1 (K.retained e hK).2 (K.post_test j hj e hLeaf hLab hK) (K.cover e) HCov.1 HCov.2
  exact ⟨(gainHighProject_mem _ _ (K.cover e)).mpr HC,HCov.2⟩

theorem GainCleanCostRow.actual_pair_fee
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (K : GainCleanCostRow C A T c) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (h2 : b.card=2) (hRank : ∀ e∈b,2≤(ed e).card) :
    K.residual C A T c≤1/24 := by
  classical
  let H := priceHigh h τ Finset.univ
  let ed' (e : GainHighLabelType h τ) := ed e.1
  have hLI : LinearIndependent ℝ (fun e : GainHighLabelType h τ=>fun v : V=>incidence ed' v e) :=
    hli.comp _ Subtype.val_injective
  exact K.B.gain_live_residual_pair_fee K.keep (gainHighProject H t) (gainHighProject H b) K.cover K.J
    hLI C.projected_right_subset (C.projected_right_card.symm ▸ h2)
    (fun e he=>hRank e.1 ((gainHighProject_mem H b e).mp he))
    (fun j hj hAct e hLeaf hLab hK=>K.projected_cover_in_right C A T c ht j hj hAct e hLeaf hLab hK)

#print axioms GainCleanCostRow.actual_pair_fee
end
end FKS
