import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Pratt
noncomputable section
set_option maxHeartbeats 1400000

/-- Finite numeric ledger shared by the true unmarked prime and model sums,
after the distinct counting normalizations have been applied. -/
theorem pratt_label_unmarked_budget (a γ ε U Q s N M L E : ℝ)
    (hU : 1≤U) (hQ : 0≤Q) (hs : 0<s) (hN : 0≤N) (hNQ : N≤2*Q)
    (hM : 0≤M) (hMU : M≤U^ε) (hL : 0≤L) (hE : 0≤E)
    (hGap : ε≤γ-a) (hε : ε≤1) :
    M*(N*(L/s)*U^(-γ)+E*Q*U^(-(a+1))/s) ≤
      (2*L+E)*Q*U^(-a)/s := by
  have hUp : 0<U := by linarith
  have Hγ : U^ε*U^(-γ)≤U^(-a) := by
    rw [←Real.rpow_add hUp]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have HE : U^ε*U^(-(a+1))≤U^(-a) := by
    rw [←Real.rpow_add hUp]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  calc
    _ ≤ U^ε*((2*Q)*(L/s)*U^(-γ)+E*Q*U^(-(a+1))/s) :=
      mul_le_mul hMU (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNQ (by positivity)) (Real.rpow_nonneg hUp.le _)) _)
        (by positivity) (Real.rpow_nonneg hUp.le _)
    _ = (2*Q*(L/s))*(U^ε*U^(-γ))+(E*Q/s)*(U^ε*U^(-(a+1))) := by ring
    _ ≤ (2*Q*(L/s))*U^(-a)+(E*Q/s)*U^(-a) :=
      add_le_add (mul_le_mul_of_nonneg_left Hγ (by positivity))
        (mul_le_mul_of_nonneg_left HE (by positivity))
    _ = _ := by ring

#print axioms pratt_label_unmarked_budget
end
end Pratt
