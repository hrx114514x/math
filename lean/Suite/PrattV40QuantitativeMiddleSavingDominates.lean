import Suite.PrattV40QuantitativeLogStarGainSubpower
import Suite.PrattV40QuantitativeSourceRealToNatCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Filter Classical
noncomputable section

/-- The original Section 8 gap between the middle-row saving and the
residue-column, shift, and endpoint overhead exponents. -/
theorem source_middle_saving_dominates
    (γ c A D : ℝ) (hγ : 0<γ) (hc : 0<c) (hA : 0<A) (hD : 0<D) :
    ∀ᶠ T : ℝ in atTop,
      A*T*Real.log (Real.log T)+D*T ≤
        c*T*(Real.log T)^(3/4:ℝ)/Real.exp (γ*(sourceLogStar T:ℝ)) := by
  have H := source_logstar_gain_subpower γ (1/2) hγ (by norm_num)
  let W := (4*A+D)/c
  have hW : 0<W := by dsimp [W]; positivity
  filter_upwards [H,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (W^4))),
    eventually_ge_atTop (1:ℝ)] with T hG hR hT
  let R := Real.log T
  let V := R^(1/4:ℝ)
  have hR1 : 1≤R := (le_max_left _ _).trans hR
  have hR0 : 0<R := by linarith
  have hV : 0<V := Real.rpow_pos_of_pos hR0 _
  have hV1 : 1≤V := Real.one_le_rpow hR1 (by norm_num)
  have hV4 : V^4=R := by
    dsimp [V]
    rw [←Real.rpow_natCast,←Real.rpow_mul hR0.le]
    norm_num
  have hVW : W≤V := by
    have H : W^4≤V^4 := by rw [hV4]; exact (le_max_right _ _).trans hR
    exact (pow_le_pow_iff_left₀ hW.le hV.le (by decide : (4:ℕ)≠0)).mp H
  have hRlog : Real.log R≤4*V := by
    have H : V=Real.exp (Real.log R/4) := by
      dsimp [V]
      rw [Real.rpow_def_of_pos hR0]
      congr 1
      ring
    rw [H]
    linarith [Real.add_one_le_exp (Real.log R/4)]
  have hV2 : V^2=R^(1/2:ℝ) := by
    dsimp [V]
    rw [←Real.rpow_natCast,←Real.rpow_mul hR0.le]
    norm_num
  have hDiv : R^(3/4:ℝ)/V=V^2 := by
    apply (div_eq_iff hV.ne').mpr
    rw [hV2]
    change _ = R^(1/2:ℝ)*R^(1/4:ℝ)
    rw [←Real.rpow_add hR0]
    norm_num
  have hG' : Real.exp (γ*(sourceLogStar T:ℝ))≤V := by
    rw [show (1/2:ℝ)/2=1/4 by norm_num] at hG
    exact hG
  have hV3 : (4*A+D)*V≤c*V^2 := by
    have H := (div_le_iff₀ hc).mp hVW
    nlinarith [mul_le_mul_of_nonneg_right H hV.le]
  have hNorm : A*Real.log R+D≤c*V^2 := by
    have H := mul_le_mul_of_nonneg_left hRlog hA.le
    nlinarith [mul_le_mul_of_nonneg_left hV1 hD.le]
  calc
    _ = T*(A*Real.log R+D) := by dsimp [R]; ring
    _ ≤ T*(c*V^2) := mul_le_mul_of_nonneg_left hNorm (by linarith)
    _ = c*T*(R^(3/4:ℝ)/V) := by rw [hDiv]; ring
    _ ≤ _ := by
      have h0 : 0≤c*T*R^(3/4:ℝ) := by positivity
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_left h0 (Real.exp_pos _) hG'

#print axioms source_middle_saving_dominates
end
end QuantitativePratt
