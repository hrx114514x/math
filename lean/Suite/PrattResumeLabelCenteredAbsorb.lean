import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped Topology
noncomputable section

theorem pratt_label_absorb_real_power_log (e d C δ : ℝ)
    (he : e<d) (hC : 0≤C) (hδ : 0<δ) :
    ∀ᶠ U : ℝ in atTop, C*U^e*(1+Real.log U)≤δ*U^d := by
  let γ := (d-e)/2
  have hγ : 0<γ := by unfold γ; linarith
  have hL := (isLittleO_log_rpow_atTop (r:=γ) hγ).bound (by norm_num : (0:ℝ)<1)
  have hCγ : Tendsto (fun U:ℝ=>(2*C)*U^(-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hγ).const_mul (2*C)
  filter_upwards [hL,hCγ.eventually (eventually_lt_nhds hδ),eventually_ge_atTop (1:ℝ)] with U hL hS hU
  have hU₀ : 0<U := by linarith
  have hP : 0<U^e := Real.rpow_pos_of_pos hU₀ _
  have hL' : Real.log U ≤ U^γ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hU),
      abs_of_nonneg (Real.rpow_nonneg hU₀.le _),one_mul] using hL
  have hA : 1+Real.log U≤2*U^γ := by linarith [Real.one_le_rpow hU hγ.le]
  calc
    _ ≤ C*U^e*(2*U^γ) := mul_le_mul_of_nonneg_left hA (mul_nonneg hC hP.le)
    _ = ((2*C)*U^(-γ))*U^d := by
      calc
        _ = (2*C)*(U^e*U^γ) := by ring
        _ = (2*C)*U^(e+γ) := by rw [Real.rpow_add hU₀]
        _ = (2*C)*U^(-γ+d) := by congr 2; unfold γ; ring
        _ = _ := by rw [Real.rpow_add hU₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hS.le (Real.rpow_nonneg hU₀.le _)

theorem pratt_label_absorb_real_power (e d C δ : ℝ)
    (he : e<d) (hC : 0≤C) (hδ : 0<δ) :
    ∀ᶠ U : ℝ in atTop, C*U^e≤δ*U^d := by
  filter_upwards [pratt_label_absorb_real_power_log e d C δ he hC hδ,
    eventually_ge_atTop (1:ℝ)] with U h hU
  refine le_trans ?_ h
  exact le_mul_of_one_le_right (mul_nonneg hC (Real.rpow_nonneg (by linarith) _))
    (by linarith [Real.log_nonneg hU])

#print axioms pratt_label_absorb_real_power_log
#print axioms pratt_label_absorb_real_power
end
end Pratt
