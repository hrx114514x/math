import Suite.PrattResumeTinyPrimeContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
noncomputable section
set_option maxHeartbeats 950000

/-- Uniform choice of the number of further tiny links, including the
    TV cutoff factor and the sum over lengths. -/
theorem pratt_tiny_continuation_cutoff (C A : ℝ) (hC : 2≤C) (hA : 0<A) :
    ∃ ξ : ℝ, 0<ξ ∧ ξ≤1 ∧ ∀ᶠ u : ℝ in atTop, ∀ h : ℕ, ∀ V : ℝ,
      (h:ℝ)≤ξ*Real.log u → 0≤V → V≤A*Real.log u →
      2*C^h*V^(1/4:ℝ)≤u^(1/16:ℝ) := by
  let ξ := 1/(32*(1+Real.log C))
  have hLog : 0<Real.log C := Real.log_pos (by linarith)
  have hξ : 0<ξ := by unfold ξ; positivity
  have hξ₁ : ξ≤1 := by
    unfold ξ
    exact (div_le_one (by positivity)).mpr (by linarith only [hLog])
  refine ⟨ξ,hξ,hξ₁,?_⟩
  have HA := (isLittleO_log_rpow_atTop (r:=1/8) (by norm_num)).bound
    (show 0<1/(16*A) by positivity)
  filter_upwards [HA,eventually_ge_atTop (1:ℝ)] with u hu hu₁
  intro h V hH hV hVA
  have hLu := Real.log_nonneg hu₁
  have hup : 0<u := by linarith only [hu₁]
  rw [Real.norm_of_nonneg hLu,Real.norm_of_nonneg (Real.rpow_nonneg hup.le _)] at hu
  have HX : 16*V≤u^(1/8:ℝ) := by
    have HH := (le_div_iff₀ (show 0<16*A by positivity)).mp
      (show Real.log u≤u^(1/8:ℝ)/(16*A) by convert hu using 1 <;> ring)
    have HH' := mul_le_mul_of_nonneg_left hVA (show 0≤(16:ℝ) by norm_num)
    linarith only [HH,HH']
  have HH : C^h≤u^(1/32:ℝ) := by
    have hCp : 0<C := by linarith
    have E : C^h=Real.exp ((h:ℝ)*Real.log C) := by
      rw [Real.exp_nat_mul,Real.exp_log hCp]
    rw [E,Real.rpow_def_of_pos hup]
    apply Real.exp_le_exp.mpr
    have HB := mul_le_mul_of_nonneg_right hH hLog.le
    have hB : ξ*Real.log C≤1/32 := by
      unfold ξ
      have H : 0<32*(1+Real.log C) := by positivity
      rw [one_div_mul_eq_div,div_le_div_iff₀ H (by norm_num)]
      linarith only [hLog]
    have HH := mul_le_mul_of_nonneg_right hB hLu
    nlinarith only [HB,HH]
  have HH' : 2*V^(1/4:ℝ)≤u^(1/32:ℝ) := by
    have H := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0:ℝ)≤16) hV) HX
      (by norm_num : (0:ℝ)≤1/4)
    rw [←Real.rpow_mul hup.le,show (1/8:ℝ)*(1/4)=1/32 by norm_num,
      Real.mul_rpow (by norm_num) hV] at H
    have e : (16:ℝ)^(1/4:ℝ)=2 := by
      rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,←Real.rpow_natCast_mul (by norm_num),
        show ((4:ℕ):ℝ)*(1/4:ℝ)=1 by norm_num,Real.rpow_one]
    rwa [e] at H
  calc
    _ = C^h*(2*V^(1/4:ℝ)) := by ring
    _ ≤ u^(1/32:ℝ)*u^(1/32:ℝ) := mul_le_mul HH HH' (by positivity) (by positivity)
    _ = _ := by rw [←Real.rpow_add hup]; norm_num

#print axioms pratt_tiny_continuation_cutoff
end
end Pratt
