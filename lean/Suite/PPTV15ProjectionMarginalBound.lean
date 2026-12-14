import Suite.PPTV15CompressionTrace
import Suite.PPTV15ContractionTrace

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I D Y : Type} [Fintype I] [Fintype D] [Fintype Y] [DecidableEq D] [DecidableEq Y]
local notation "M" => Matrix D D ℂ
local notation "form" => LeanSuite.GlueV10.form

theorem bobMarginal_eq_marginalL (X : Matrix (D×Y) (D×Y) ℂ) :
    bobMarginal X=LeanSuite.GlueV10.marginalL X := rfl

/-- Projection-trace cost from a fixed generating list for its range,
without needing orthonormal basis data. -/
theorem projection_trace_bound (A P : M) (hA : A.PosSemidef) (hP : P.IsHermitian)
    (hPP : P*P=P) (v : I→D→ℂ) (c : D→I→ℂ)
    (hc : ∀ d, (fun a => P a d)=∑ i,c d i•v i) (K : ℝ)
    (hK : ∀ i, (form A (v i) (v i)).re≤K) :
    (P*A).trace.re ≤ ((Fintype.card I:ℝ)*(∑ j, ∑ i, ‖c j i‖^2))*K := by
  have h := trace_compression_via_generators A hA P v c hc K hK
  have e : (Pᴴ*A*P).trace=(P*A).trace := by
    rw [(show Pᴴ=P from hP),Matrix.trace_mul_comm (P*A),← Matrix.mul_assoc,hPP]
  rwa [← e]

/-- Exact general bound for the marginal cost of the fixed local
projectors appearing in the source correction. -/
theorem projection_contract_cost (X : Matrix (D×Y) (D×Y) ℂ)
    (hX : X.PosSemidef) (P : M) (hP : P.IsHermitian) (hPP : P*P=P)
    (hPT : Pᵀ=P) (v : I→D→ℂ) (c : D→I→ℂ)
    (hc : ∀ d, (fun a => P a d)=∑ i,c d i•v i) (K : ℝ)
    (hK : ∀ i, (form (bobMarginal X) (v i) (v i)).re≤K) :
    (contractLocal P X).trace.re ≤ ((Fintype.card I:ℝ)*(∑ j, ∑ i, ‖c j i‖^2))*K := by
  rw [trace_contractLocal,hPT]
  apply projection_trace_bound _ _ _ hP hPP _ _ hc K hK
  rw [bobMarginal_eq_marginalL]
  exact LeanSuite.GlueV10.marginalL_psd hX

#print axioms projection_contract_cost
end
end LeanSuite.PPTSlot
