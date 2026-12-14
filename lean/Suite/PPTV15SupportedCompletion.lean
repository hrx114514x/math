import Suite.PPTV15ActualCompletion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "form" => LeanSuite.GlueV10.form

/-- Supported completion on the exact designated subspace projector
rather than adding an identity operator on its complement. -/
theorem supported_positive_completion (P C0 C1 : Matrix D D ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P)
    (h0 : C0.PosSemidef) (h1 : C1.IsHermitian)
    (s0 : P*C0*P=C0) (s1 : P*C1*P=C1)
    (hk : ∀ v, C0*ᵥv=0 → 0 ≤ form C1 v v) :
    ∃ M : ℕ, 0<M ∧ ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t≤ε →
      (C1 + ((t^3:ℝ):ℂ) • P + (((M:ℝ)/t^3:ℝ):ℂ) • C0).PosSemidef := by
  obtain ⟨M,hM,ε,he,h⟩ := actual_positive_completion C0 C1 h0 h1 hk
  refine ⟨M,hM,ε,he,fun t ht hte => ?_⟩
  have hc := (h t ht hte).mul_mul_conjTranspose_same P
  rw [hP] at hc
  convert hc using 1
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,smul_mul_assoc,mul_one,s0,s1,hPP]

#print axioms supported_positive_completion
end
end LeanSuite.PPTSlot
