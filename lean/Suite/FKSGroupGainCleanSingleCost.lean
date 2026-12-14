import Suite.FKSGroupGainCleanSingle
import Suite.FKSGroupGainProjectedPartition
import Suite.FKSGroupGainStaticMargin

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t : Finset E} {τ σ ℓ : ℝ}

/-- For the true projected high clique partition of the two original
draws, an isolated clean opposing link contributes zero ordinary
cost and blocks residual charge at the pivot, before tie averaging. -/
theorem gain_clean_single_actual_one_side
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (e f : {e : E // e∈priceHigh h τ Finset.univ}) (c : E→Option V)
    (heS : e.1∈t)
    (hA : e.1∈A.active) (hT : f.1∈T.active) (hfA : f.1∈A.active)
    (hB : blockers ed (priceHigh h τ t) f.1={e.1})
    (hC : blockers ed (priceHigh h τ s) e.1={f.1})
    (heL : lowInterference ed h τ t f.1≤σ*τ)
    (hfL : lowInterference ed h τ s e.1≤σ*τ)
    (B : RetainedStarCatalogue (fun e : {e : E // e∈priceHigh h τ Finset.univ}=>ed e.1)
      (A.gainHighLabel c)) :
    gainRobustOrdinary ed (A.kept c) e.1=0 ∧
      ¬B.creditData.active (gainHighProject (priceHigh h τ Finset.univ) t) (Sum.inl f) := by
  obtain ⟨hpiv,hStrict⟩ := A.gain_clean_single_one_side T e.1 f.1 hT hfA hB hC heL hfL hA
  refine ⟨A.gain_strict_ordinary_zero e.1 hStrict c,?_⟩
  have he : e∈gainHighProject (priceHigh h τ Finset.univ) t :=
    (gainHighProject_mem _ _ e).mpr heS
  apply gain_clean_single_catalogue_inactive B _ e he
  unfold TolerantSamplingDraw.gainHighLabel
  have hK : A.kept c e.1 := Or.inl hStrict
  rw [dif_pos hK]
  exact congrArg Sum.inl (Subtype.ext hpiv)

#print axioms gain_clean_single_actual_one_side
end
end FKS
