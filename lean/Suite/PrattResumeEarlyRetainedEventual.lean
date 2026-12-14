import Suite.PrattResumeEarlyRetainedSplit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter Set Classical Asymptotics
open scoped Topology
noncomputable section

theorem pratt_early_retained_eventual_parameters :
    ∀ᶠ Q : ℕ in atTop,
      let L := Real.log (Q:ℝ)
      Real.exp (10000+Real.exp 2)≤(Q:ℝ) ∧
      1000000≤L ∧ Real.exp 1≤L ∧ 8*Real.log L≤L^(1/128000:ℝ) ∧
      ∀ j : ℕ, (j:ℝ)≤L^(1/32:ℝ) →
        100000*((j+1:ℕ):ℝ)*Real.log L≤L ∧
        ((10000*Real.exp 12)*((j+1:ℕ):ℝ)*Real.log L)/L≤L^(-(7/8:ℝ)) := by
  let C := 10000*Real.exp 12
  have hC : 0<C := by dsimp [C]; positivity
  have hC2 : 100000≤C := by
    have H := Real.add_one_le_exp (12:ℝ)
    dsimp [C]
    linarith
  have hNat : Tendsto (fun Q : ℕ=>(Q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hNat
  have hO := ((isLittleO_log_rpow_atTop (r:=(1/16:ℝ)) (by norm_num)).comp_tendsto hL).bound
    (show 0<1/(2*C) by positivity)
  have hR := ((isLittleO_log_rpow_atTop (r:=(1/128000:ℝ)) (by norm_num)).comp_tendsto hL).bound
    (show (0:ℝ)<1/8 by norm_num)
  filter_upwards [hNat.eventually_ge_atTop (Real.exp (10000+Real.exp 2)),hL.eventually_ge_atTop 1000000,
    hL.eventually_ge_atTop (Real.exp 1),hO,hR] with Q hQ hW hE hO hR
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  change 1000000≤L at hW
  have hL1 : 1≤L := by linarith only [hW]
  have hL0 := zero_lt_one.trans_le hL1
  have hU : 0≤U := Real.log_nonneg hL1
  have hR' : 8*U≤L^(1/128000:ℝ) := by
    change ‖U‖≤(1/8:ℝ)*‖L^(1/128000:ℝ)‖ at hR
    rw [Real.norm_of_nonneg hU,Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hR
    linarith only [hR]
  refine ⟨hQ,hW,hE,hR',?_⟩
  intro j hj
  let D := C*((j+1:ℕ):ℝ)*U/L
  have hjU := hj.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1/32:ℝ)≤1/16))
  have hK1 : ((j+1:ℕ):ℝ)≤2*L^(1/16:ℝ) := by
    push_cast
    have hY₀ : 1≤L^(1/16:ℝ) := Real.one_le_rpow hL1 (by norm_num)
    linarith only [hjU,hY₀]
  have hO' : U≤(1/(2*C))*L^(1/16:ℝ) := by
    change ‖U‖≤(1/(2*C))*‖L^(1/16:ℝ)‖ at hO
    rwa [Real.norm_of_nonneg hU,Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hO
  have hD₀ : 0≤D := by dsimp only [D]; positivity
  have hD₁ : D≤L^(-(7/8:ℝ)) := by
    have H₁ := mul_le_mul hK1 hO' hU (by positivity : 0≤2*L^(1/16:ℝ))
    have H₂ := mul_le_mul_of_nonneg_left H₁ hC.le
    have HC : C*(2*L^(1/16:ℝ)*(1/(2*C)*L^(1/16:ℝ)))=L^(1/8:ℝ) := by
      rw [show (1/8:ℝ)=(1/16:ℝ)+1/16 by norm_num,Real.rpow_add hL0]
      field_simp [hC.ne']; ring
    have H₃ : C*((j+1:ℕ):ℝ)*U≤L^(1/8:ℝ) :=
      (show C*((j+1:ℕ):ℝ)*U≤C*(2*L^(1/16:ℝ)*(1/(2*C)*L^(1/16:ℝ))) by
        simpa only [mul_assoc] using H₂).trans_eq HC
    exact (div_le_div_of_nonneg_right H₃ hL0.le).trans_eq (by
      rw [show -(7/8:ℝ)=1/8-1 by norm_num,Real.rpow_sub hL0,Real.rpow_one])
  have hD1 : D≤1 := hD₁.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
  have hDim : 100000*((j+1:ℕ):ℝ)*U≤L := by
    have H' := (div_le_iff₀ hL0).mp hD1
    exact ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2 (by positivity : 0≤((j+1:ℕ):ℝ))) hU).trans
      (by simpa only [D,one_mul] using H'))

  exact ⟨hDim,hD₁⟩

#print axioms pratt_early_retained_eventual_parameters
end
end Pratt
