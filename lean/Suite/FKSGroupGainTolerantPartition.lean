import Suite.FKSGroupGainOneSide
import Suite.FKSSamplingTolerantAssignment

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s : Finset E} {τ σ ℓ : ℝ}

theorem TolerantSamplingDraw.kept_pivot_label
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e : E) (he : A.kept c e) :
    ∃ f∈priceHigh h τ s,A.label c e=Sum.inl f := by
  have HU : A.usable e := by
    rcases he with H|⟨H,_⟩
    · exact H.1
    · exact H.1
  refine ⟨A.pivot e,?_,?_⟩
  · have HP := (A.pivot_spec e HU).1
    exact (Finset.mem_filter.mp HP).1
  · simp [TolerantSamplingDraw.label,he]

theorem TolerantSamplingDraw.unkept_singleton_label
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V)
    (e : E) (he : ¬A.kept c e) : A.label c e=Sum.inr e := by
  simp [TolerantSamplingDraw.label,he]

/-- Apply the exact clipped deterministic baseline to the literal robust
strict/tied/rejected partition and its actual high pivots. -/
theorem TolerantSamplingDraw.gain_clipped_partition_baseline
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (c : E→Option V) (x : E→ℝ) :
    let w := edgeMass ed x
    internalCost (A.label c) ed x≤
      (((priceHigh h τ s).card:ℝ)-(∑ e,w e))/3+
      (∑ e,w e*gainRobustOrdinary ed (A.kept c) e)+
      ∑ f∈priceHigh h τ s,(orderedPartCost ed x (A.label c) (Sum.inl f)-
        (1-cliqueMass (A.label c) w (Sum.inl f))/3) := by
  classical
  exact gain_robust_partition_baseline ed (A.label c) x (priceHigh h τ s) (A.kept c)
    A.inhabitedEdges (A.kept_pivot_label c) (A.unkept_singleton_label c)

#print axioms TolerantSamplingDraw.gain_clipped_partition_baseline
end
end FKS
