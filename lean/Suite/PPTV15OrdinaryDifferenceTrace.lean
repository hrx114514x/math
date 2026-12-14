import Suite.PPTV15DifferenceTrace
import Suite.PPTV15OrdinaryAnchorMarginal
import Suite.PPTV15ActualAnchorRestore

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A F B : Type} [Fintype R] [Fintype F] [Fintype B]
variable [DecidableEq R] [DecidableEq F] [DecidableEq B] [Nonempty F] [AddCommGroup A] [Module ℂ A]
local notation "H" => R×R×F×F
local notation "form" => LeanSuite.GlueV10.form

theorem actual_ordinary_anchor_contrast (α : A) (U : F→Submodule ℂ A)
    (X : Matrix ((AllTests (R:=R) α U×H)×B) ((AllTests (R:=R) α U×H)×B) ℂ)
    (hX : ∀ p q, (¬validOrdinaryLabel α U p.1.1 p.1.2 ∨ ¬validOrdinaryLabel α U q.1.1 q.1.2) → X p q=0)
    (q q' : AllTests (R:=R) α U) :
    form (bobMarginal X) (ordinaryAnchor α U q-ordinaryAnchor α U q')
        (ordinaryAnchor α U q-ordinaryAnchor α U q') =
      (collapseTest X q q+collapseTest X q' q'-collapseTest X q q'-collapseTest X q' q).trace := by
  classical
  simp only [LeanSuite.GlueV10.form_subR,LeanSuite.GlueV10.form_subL,
    actual_ordinary_anchor_marginal α U X hX,Matrix.trace_sub,Matrix.trace_add]
  ring

/-- Traces over the actual D0 from the paper, made from non-padding
anchor coordinates; a rational parameter is enough for induction. -/
theorem actual_ordinary_difference_projection_trace (α : A) (U : F→Submodule ℂ A)
    (q₀ : AllTests (R:=R) α U)
    (letT : ℚ→Matrix ((AllTests (R:=R) α U×H)×B) ((AllTests (R:=R) α U×H)×B) ℂ)
    (ε C : ℝ) (C0 : 0≤C)
    (hX : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε → (letT t).PosSemidef)
    (hs : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε → ∀ p q,
      (¬validOrdinaryLabel α U p.1.1 p.1.2 ∨ ¬validOrdinaryLabel α U q.1.1 q.1.2) → letT t p q=0)
    (hc : ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε → ∀ q, q≠q₀ →
      (collapseTest (letT t) q₀ q₀ + collapseTest (letT t) q q
        - collapseTest (letT t) q₀ q - collapseTest (letT t) q q₀).trace.re≤C*(t:ℝ)) :
    let P := actualSubspaceProjector (diffSpace (ordinaryAnchor α U q₀) (ordinaryAnchor α U))
    ∃ K : ℝ, 0≤K ∧ ∀ t : ℚ, 0<(t:ℝ) → (t:ℝ)≤ε →
      (P*bobMarginal (letT t)).trace.re≤K*(t:ℝ) := by
  classical
  dsimp only
  let S := diffSpace (ordinaryAnchor α U q₀) (ordinaryAnchor α U)
  let P := actualSubspaceProjector S
  let v := fun q : AllTests (R:=R) α U => ordinaryAnchor α U q₀-ordinaryAnchor α U q
  have he (d : AllTests (R:=R) α U×H) :
      ∃ c : AllTests (R:=R) α U→ℂ, ∑ i,c i•v i=(fun i => P i d) := by
    have hmem : (fun i => P i d)∈S := by
      have e : P*ᵥ(Pi.single d (1:ℂ))=(fun i => P i d) := Matrix.mulVec_single_one _ _
      have hf : P*ᵥ(fun i => P i d)=(fun i => P i d) := by
        rw [← e,Matrix.mulVec_mulVec,actualSubspaceProjector_idempotent]
      exact (actualSubspaceProjector_fixes_iff S _).mp hf
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  choose c hc' using he
  let K := (Fintype.card (AllTests (R:=R) α U):ℝ)*(∑ j, ∑ i, ‖c j i‖^2)*C
  refine ⟨K,by dsimp [K]; positivity,fun t ht hte => ?_⟩
  have hM : (bobMarginal (letT t)).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd (hX t ht hte)
  have hN (q : AllTests (R:=R) α U) : (form (bobMarginal (letT t)) (v q) (v q)).re≤C*(t:ℝ) := by
    by_cases h : q=q₀
    · subst q
      simp [v,LeanSuite.GlueV10.form,mul_nonneg C0 ht.le]
    · unfold v
      rw [actual_ordinary_anchor_contrast α U _ (hs t ht hte)]
      exact hc t ht hte q h
  have h := projection_trace_bound (bobMarginal (letT t)) P hM (actualSubspaceProjector_hermitian S)
    (actualSubspaceProjector_idempotent S) v c (fun d => (hc' d).symm) _ hN
  change (P*bobMarginal (letT t)).trace.re≤K*(t:ℝ)
  exact h.trans_eq (by dsimp [K]; ring)

#print axioms actual_ordinary_difference_projection_trace
end
end LeanSuite.PPTSlot
