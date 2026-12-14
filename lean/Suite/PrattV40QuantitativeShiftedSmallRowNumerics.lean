import Suite.PrattV40QuantitativeDyadicTailNumeric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

theorem source_shifted_exponent_formula (R : ℝ) (hR : 0<R) (hL : 1≤Real.log R) :
    let e := 4*Real.log R/R
    (56/5:ℝ)*Real.exp (-e*R)/(R*e)≤(14/5:ℝ)*R^(-4:ℝ) := by
  intro e
  have hLR : 0<Real.log R := by linarith
  have hDen : R*e = 4*Real.log R := by
    dsimp [e]
    field_simp <;> ring
  have he : -e*R = (-4:ℝ)*Real.log R := by
    dsimp [e]
    field_simp <;> ring
  rw [hDen,he,mul_comm (-4:ℝ),←Real.rpow_def_of_pos hR]
  apply (div_le_iff₀ (show 0<4*Real.log R by positivity)).mpr
  nlinarith [mul_nonneg (Real.rpow_nonneg hR.le (-4:ℝ)) (sub_nonneg.mpr hL)]

theorem source_exp_difference_small (x : ℝ) (hx : 0≤x) (h1 : x≤1/2) : Real.exp x-1≤2*x := by
  have h2 : 0<1-x := by linarith
  have H := Real.add_one_le_exp (-x)
  have HH := one_div_le_one_div_of_le h2 (show 1-x≤Real.exp (-x) by linarith)
  rw [Real.exp_neg,one_div,inv_inv] at HH
  have H₂ : 1/(1-x) ≤ 1+2*x := by
    apply (div_le_iff₀ h2).mpr
    nlinarith [mul_nonneg hx (show 0≤1-2*x by linarith)]
  linarith [HH.trans H₂]

theorem source_shifted_small_row_numerics (C : ℝ) (hC : 0≤C) (B : ℕ) (hB : 1≤B)
    (hCB : C*B ≤ Real.exp (-10)/100) :
    Real.exp (C*B)+Real.exp 4*Real.exp (-9) ≤ 2 ∧
    Real.exp (-10)+(B:ℝ)*(Real.exp C-1)*(Real.exp C)^(B-1) ≤ Real.exp (-9) := by
  have hδ : 0<Real.exp (-10)/100 := by positivity
  have hδ' : Real.exp (-10)/100≤1/100 := by
    have H := Real.exp_le_exp.mpr (show (-10:ℝ)≤0 by norm_num)
    rw [Real.exp_zero] at H
    linarith
  have hCB0 : 0≤C*(B:ℝ) := by positivity
  have hC0 : C≤C*(B:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (show (1:ℝ)≤B by exact_mod_cast hB) hC
  have heCB := source_exp_difference_small (C*B) hCB0 (by linarith)
  have heC := source_exp_difference_small C hC (by linarith)
  have he0 : 0≤Real.exp C-1 := by
    have h := Real.exp_le_exp.mpr hC
    rw [Real.exp_zero] at h
    linarith
  have hpow : (Real.exp C)^(B-1)≤2 := by
    rw [←Real.exp_nat_mul]
    have h : ((B-1:ℕ):ℝ)*C≤C*(B:ℝ) := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B 1) hC
    linarith [Real.exp_le_exp.mpr h]
  constructor
  · rw [←Real.exp_add,show (4:ℝ)+(-9)=(-5) by norm_num]
    have h := Real.exp_le_exp.mpr (show (-5:ℝ)≤-1 by norm_num)
    have hneg : Real.exp (-1)≤1/2 := by
      rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    linarith [h.trans hneg]
  · have H₁ : (B:ℝ)*(Real.exp C-1)*(Real.exp C)^(B-1) ≤ (B:ℝ)*(2*C)*2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left heC (Nat.cast_nonneg _)) hpow
        (by positivity) (by positivity)
    have H₂ : (B:ℝ)*(2*C)*2≤Real.exp (-10) := by linarith
    have H₃ : 2*Real.exp (-10)≤ Real.exp (-9) := by
      rw [show (-9:ℝ)=-10+1 by norm_num,Real.exp_add]
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)
    linarith [H₁.trans H₂]

#print axioms source_shifted_exponent_formula
#print axioms source_shifted_small_row_numerics
end
end QuantitativePratt
