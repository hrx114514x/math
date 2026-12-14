import Suite.PPTV15ProjectionMarginalBound

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem anchor_line_trace_uniform (a : A→ℂ) (P : Matrix A A ℂ)
    (hp : P.IsHermitian) (hi : P*P=P)
    (hf : ∀ v,P*ᵥv=v → v∈Submodule.span ℂ ({a}:Set (A→ℂ))) :
    ∃ M : ℝ, 0≤M ∧
      ∀ X : Matrix (A×B) (A×B) ℂ, X.PosSemidef →
        LeanSuite.GlueV10.form (bobMarginal X) a a=1 → (P*bobMarginal X).trace.re≤M := by
  classical
  have h (d : A) : ∃ c : ℂ, c•a=(fun j => P j d) := by
    apply Submodule.mem_span_singleton.mp
    apply hf
    have e : P*ᵥ(Pi.single d 1)=(fun j => P j d) := Matrix.mulVec_single_one _ _
    rw [← e,Matrix.mulVec_mulVec,hi]
  choose c hc using h
  let M := ∑ j, ‖c j‖^2
  refine ⟨M,by dsimp [M]; positivity,fun X hX hx => ?_⟩
  have ps : (bobMarginal X).PosSemidef := by
    rw [bobMarginal_eq_marginalL]
    exact LeanSuite.GlueV10.marginalL_psd hX
  have hh := projection_trace_bound (bobMarginal X) P ps hp hi
    (fun _ : Unit => a) (fun d _ => c d) (fun d => by simpa using (hc d).symm)
    1 (fun _ => by simp [hx])
  simpa [M] using hh

#print axioms anchor_line_trace_uniform
end
end LeanSuite.PPTSlot
