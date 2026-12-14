import Suite.PrattV40QuantitativeSourceRealToNatCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Classical Filter
noncomputable section

theorem source_floor_power_eventual (κ : ℝ) (hκ : 0<κ) (U₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      U₀≤⌊(X:ℝ)^κ⌋₊ ∧ (X:ℝ)^κ/2≤(⌊(X:ℝ)^κ⌋₊:ℕ) ∧
        (⌊(X:ℝ)^κ⌋₊:ℕ)≤(X:ℝ)^κ := by
  have hGrow := (tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hGrow.eventually (eventually_ge_atTop (max (2:ℝ) (U₀:ℝ)))] with X hX
  simp only [Function.comp_apply] at hX
  have hX₂ := (le_max_left _ _).trans hX
  have hU₀ := (le_max_right _ _).trans hX
  refine ⟨Nat.le_floor hU₀,?_,Nat.floor_le (by positivity)⟩
  linarith [Nat.lt_floor_add_one ((X:ℝ)^κ)]

theorem source_log_growth_one_le_power (κ : ℝ) (hκ : 0<κ) :
    ∀ᶠ X : ℕ in atTop,1+Real.log (X:ℝ)≤(X:ℝ)^κ := by
  have hLit := (isLittleO_log_rpow_atTop (r:=κ) hκ).bound (show 0<(1/2:ℝ) by norm_num)
  have hN := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hR := (tendsto_rpow_atTop hκ).comp hN
  filter_upwards [hN.eventually hLit,hR.eventually (eventually_ge_atTop (2:ℝ)),
    eventually_ge_atTop (1:ℕ)] with X hX hR h1
  simp only [Function.comp_apply] at hR
  have H : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  simp only [Real.norm_eq_abs,abs_of_nonneg H,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hX
  linarith

theorem source_natLog_upper_of_le_pow_real (Y X : ℕ) (hY : 0<Y) (hX : 0<X)
    (θ : ℝ) (h : (Y:ℝ)≤(X:ℝ)^θ) :
    (Nat.log 2 (Y^2):ℝ) ≤ (2*θ/Real.log 2)*Real.log X := by
  have hlog := Nat.pow_log_le_self 2 (pow_ne_zero 2 hY.ne')
  have hP : (2:ℝ)^(Nat.log 2 (Y^2))≤(Y:ℝ)^2 := by exact_mod_cast hlog
  have H := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 (Y^2))) hP
  have hL := Real.log_le_log (show 0<(Y:ℝ) by exact_mod_cast hY) h
  rw [Real.log_rpow (by exact_mod_cast hX)] at hL
  rw [Real.log_pow,Real.log_pow] at H
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ h2).mpr (by norm_num at H ⊢; linarith)

theorem source_near_square_reciprocal (Y : ℕ) (hY : 2≤Y) :
    1/((Y:ℝ)-1)+1/(Y:ℝ)≤3/(Y:ℝ) := by
  have hY' : (2:ℝ)≤Y := by exact_mod_cast hY
  have hYp : 0<(Y:ℝ)/2 := by positivity
  have H := one_div_le_one_div_of_le hYp (show (Y:ℝ)/2≤(Y:ℝ)-1 by linarith)
  have e : 1/((Y:ℝ)/2)=2/(Y:ℝ) := by ring
  rw [e] at H
  exact (add_le_add_right H (1/(Y:ℝ))).trans_eq (by ring)

#print axioms source_floor_power_eventual
#print axioms source_log_growth_one_le_power
#print axioms source_natLog_upper_of_le_pow_real
end
end QuantitativePratt
