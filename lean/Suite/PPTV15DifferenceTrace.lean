import Suite.PPTV15AnchorContrastForm
import Suite.PPTV15ProjectionMarginalBound
import Suite.PPTV15ComplexProjector

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q L B : Type} [Fintype Q] [Fintype L] [Fintype B]
variable [DecidableEq Q] [DecidableEq L] [DecidableEq B]
local notation "D" => Q×L
local notation "W" => D→ℂ
local notation "M" => Matrix (D×B) (D×B) ℂ

def actualDiffSpace (q₀ : Q) : Submodule ℂ W :=
  Submodule.span ℂ (Set.range (fun q => groupedAnchor (H:=L) q₀-groupedAnchor q))

/-- The entire fixed difference subspace D0, not just each anchor
difference, has O(t) marginal trace via PSD compression and its
fixed generating list. -/
theorem actual_difference_projection_trace (q₀ : Q) (X : ℝ→M) (ε C : ℝ) (C0 : 0≤C)
    (hX : ∀ t, 0<t → t≤ε → (X t).PosSemidef)
    (hc : ∀ t, 0<t → t≤ε → ∀ q, q≠q₀ →
      (collapseTest (X t) q₀ q₀ + collapseTest (X t) q q
        - collapseTest (X t) q₀ q - collapseTest (X t) q q₀).trace.re≤C*t) :
    let P := actualSubspaceProjector (actualDiffSpace (L:=L) q₀)
    ∃ K : ℝ, 0≤K ∧ ∀ t, 0<t → t≤ε → (P*bobMarginal (X t)).trace.re≤K*t := by
  classical
  dsimp only
  let S := actualDiffSpace (L:=L) q₀
  let P := actualSubspaceProjector S
  let v : Q→W := fun q => groupedAnchor q₀-groupedAnchor q
  have he (d : D) : ∃ c : Q→ℂ, ∑ i,c i•v i=(fun i => P i d) := by
    have hmem : (fun i => P i d)∈S := by
      have e : P*ᵥ(Pi.single d (1:ℂ))=(fun i => P i d) := Matrix.mulVec_single_one _ _
      have hf : P*ᵥ(fun i => P i d)=(fun i => P i d) := by
        rw [← e,Matrix.mulVec_mulVec,actualSubspaceProjector_idempotent]
      exact (actualSubspaceProjector_fixes_iff S _).mp hf
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  choose c hc' using he
  let K := (Fintype.card Q:ℝ)*(∑ j : D, ∑ i : Q, ‖c j i‖^2)*C
  refine ⟨K,by dsimp [K]; positivity,fun t ht hte => ?_⟩
  have hM : (bobMarginal (X t)).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd (hX t ht hte)
  have hN (q : Q) : (LeanSuite.GlueV10.form (bobMarginal (X t)) (v q) (v q)).re≤C*t := by
    by_cases h : q=q₀
    · subst q
      simp [v,LeanSuite.GlueV10.form,mul_nonneg C0 ht.le]
    · unfold v
      rw [grouped_anchor_contrast_form]
      exact hc t ht hte q h
  have h := projection_trace_bound (bobMarginal (X t)) P hM (actualSubspaceProjector_hermitian S)
    (actualSubspaceProjector_idempotent S) v c (fun d => (hc' d).symm) (C*t) hN
  change (P*bobMarginal (X t)).trace.re≤K*t
  exact h.trans_eq (by dsimp [K]; ring)

#print axioms actual_difference_projection_trace
end
end LeanSuite.PPTSlot
