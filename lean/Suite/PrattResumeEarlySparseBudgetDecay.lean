import Suite.PrattResumeEarlyUnrestrictedRow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter Set Classical Asymptotics
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Any polynomial-logarithmic step budget, accumulated over at most
the small cutoff number of links, is absorbed by the actual sparse gate.
We pay the number of possible suffix lengths at the same time. -/
theorem pratt_early_sparse_short_budget_decay (c C : ℝ) (hc : 0<c) (hC : 0≤C) :
    ∀ᶠ w : ℝ in atTop,
      let R := C*(1+Real.log (2+w^2))
      R≤w ∧ (∀ a : ℕ, (a:ℝ)≤w^(1/32:ℝ) →
        ((a+1:ℕ):ℝ)*R^a ≤ Real.exp ((c/8)*w^(1/16:ℝ))) := by
  have hO := (isLittleO_log_rpow_atTop (r:=(1/32:ℝ)) (by norm_num)).bound
    (show 0<c/16 by positivity)
  have hO2 := (isLittleO_log_rpow_atTop (r:=(1:ℝ)) (by norm_num)).bound
    (show 0<1/(8*(1+C)) by positivity)
  filter_upwards [eventually_ge_atTop (4+4*C),hO,hO2] with w hw hO hO2
  let R := C*(1+Real.log (2+w^2))
  have hw1 : 1≤w := by linarith only [hw,hC]
  have hw0 := zero_lt_one.trans_le hw1
  have hw2 : 2≤w := by linarith only [hw,hC]
  have hLog := Real.log_nonneg hw1
  rw [Real.norm_of_nonneg hLog,Real.norm_of_nonneg (Real.rpow_nonneg hw0.le _)] at hO hO2
  rw [Real.rpow_one] at hO2
  have hlogT : Real.log (2+w^2)≤3*Real.log w := by
    have H := Real.log_le_log (show 0<2+w^2 by positivity)
      (show 2+w^2≤w^3 by nlinarith only [mul_nonneg (sub_nonneg.mpr hw2) (sq_nonneg w),sq_nonneg (w-2),hw2])
    rw [Real.log_pow] at H
    norm_num at H
    exact H
  have hR0 : 0≤R := mul_nonneg hC (add_nonneg zero_le_one (Real.log_nonneg (by nlinarith only [sq_nonneg w])))
  have hR : R≤w := by
    have H := mul_le_mul_of_nonneg_left hO2 hC
    have H' : C*(1/(8*(1+C)))≤1/8 := by
      rw [mul_one_div]
      exact (div_le_div_iff₀ (by positivity : 0<8*(1+C)) (by norm_num : (0:ℝ)<8)).mpr
        (by linarith)
    have H'' : C*Real.log w≤w/8 :=
      (show C*Real.log w≤(C*(1/(8*(1+C))))*w by convert H using 1 <;> ring).trans
        ((mul_le_mul_of_nonneg_right H' hw0.le).trans_eq (by ring))
    have hU := mul_le_mul_of_nonneg_left (show 1+Real.log (2+w^2)≤1+3*Real.log w by linarith only [hlogT]) hC
    refine hU.trans ?_
    have H3 := mul_le_mul_of_nonneg_left H'' (show (0:ℝ)≤3 by norm_num)
    rw [mul_add,mul_one]
    have E : C*(3*Real.log w)=3*(C*Real.log w) := by ring
    rw [E]
    have hcW : C≤w/4 := by linarith only [hw]
    have hLW : 3*(C*Real.log w)≤3*w/8 := by simpa only [mul_div_assoc] using H3
    have H₄ := add_le_add hcW hLW
    exact H₄.trans (by linarith only [hw0])
  refine ⟨hR,?_⟩
  intro a ha
  let V := w^(1/32:ℝ)
  have hV : 1≤V := Real.one_le_rpow hw1 (by norm_num)
  have hA : ((a+1:ℕ):ℝ)≤2*V := by push_cast; linarith only [ha,hV]
  have hp : w^a≤Real.exp ((a:ℝ)*Real.log w) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hw0,mul_comm]
  have hAV : (a:ℝ)*Real.log w≤V*Real.log w :=
    mul_le_mul_of_nonneg_right ha hLog
  have hB : (2*V)≤Real.exp (V*Real.log w) := by
    have h2 : 2*V≤w := by
      have hS : V≤Real.sqrt w := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
      have hSq := Real.sq_sqrt hw0.le
      nlinarith only [hS,hSq,Real.sqrt_nonneg w,show 4≤w by linarith only [hw,hC]]
    exact h2.trans ((Real.exp_log hw0).symm.le.trans
      (Real.exp_le_exp.mpr (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hV hLog)))
  have hProd : V*Real.log w≤c/16*w^(1/16:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hO (show 0≤V from zero_le_one.trans hV)
    change _ ≤ (c/16)*w^(1/16:ℝ)
    dsimp [V] at H ⊢
    rw [show (1/16:ℝ)=(1/32:ℝ)+1/32 by norm_num,Real.rpow_add hw0]
    convert H using 1 <;> ring
  calc
    _ ≤ (2*V)*w^a := mul_le_mul hA (pow_le_pow_left₀ hR0 hR _) (by positivity) (by positivity)
    _ ≤ Real.exp (V*Real.log w)*Real.exp (V*Real.log w) :=
      mul_le_mul hB (hp.trans (Real.exp_le_exp.mpr hAV)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hProd]

#print axioms pratt_early_sparse_short_budget_decay
end
end Pratt
