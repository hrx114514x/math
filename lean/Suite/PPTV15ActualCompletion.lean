import Suite.PPTV15DiagCompletion
import Suite.GlueV12MarginalQ

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "form" => LeanSuite.GlueV10.form

/-- A genuine finite PSD completion from the manuscript. C0 can be
arbitrarily singular, and C1 is required to be positive only on the
actual kernel of C0. The returned large multiplier is an integer.
All inequalities hold for sufficiently small real t, not merely along
an unchecked series or at one numerical parameter. -/
theorem actual_positive_completion (C0 C1 : Matrix D D ℂ)
    (h0 : C0.PosSemidef) (h1 : C1.IsHermitian)
    (hker : ∀ v, C0 *ᵥ v = 0 → 0 ≤ form C1 v v) :
    ∃ M : ℕ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t≤ε →
      (C1 + ((t^3:ℝ):ℂ) • 1 + (((M:ℝ)/t^3:ℝ):ℂ) • C0).PosSemidef := by
  classical
  let U : Matrix D D ℂ := h0.isHermitian.eigenvectorUnitary
  let e := h0.isHermitian.eigenvalues
  let B : Matrix D D ℂ := Uᴴ*C1*U
  have sp : C0=U*realDiagonal e*Uᴴ := h0.isHermitian.spectral_theorem
  have e0 (i : D) : 0 ≤ e i := h0.eigenvalues_nonneg i
  have u1 : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp h0.isHermitian.eigenvectorUnitary.2
  have u2 : Uᴴ*U=1 := unitary.coe_star_mul_self h0.isHermitian.eigenvectorUnitary
  have bH : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U h1
  have hBker (v : D → ℂ) (hv : realDiagonal e *ᵥ v=0) : 0 ≤ form B v v := by
    have ee : C0 *ᵥ (U*ᵥv)=0 := by
      rw [sp,Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,u2,mul_one,
        ← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
    change 0 ≤ form (Uᴴ*C1*U) v v
    rw [LeanSuite.GlueV10.pullback_form]
    exact hker _ ee
  obtain ⟨M,mpos,ε,ep,h⟩ := diagonal_positive_completion e e0 B bH hBker
  refine ⟨M,mpos,ε,ep,fun t ht htε => ?_⟩
  have hc := (h t ht htε).mul_mul_conjTranspose_same U
  have hb : U*B*Uᴴ=C1 := by
    calc
      _ = (U*Uᴴ)*C1*(U*Uᴴ) := by simp only [B,Matrix.mul_assoc]
      _ = _ := by rw [u1,one_mul,mul_one]
  rw [Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    hb,Matrix.mul_smul,smul_mul_assoc,mul_one,u1,
    Matrix.mul_smul,smul_mul_assoc,← sp] at hc
  exact hc

#print axioms actual_positive_completion
end
end LeanSuite.PPTSlot
