import Suite.PrattV40QuantitativeSourceFixedStartBlock
import Suite.PrattV40QuantitativeShiftedSmallRowNumerics

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_block_contraction_numeric (C x : ℝ) (n : ℕ) (hn : 1≤n)
    (hC : 0≤C) (hx : 0<x) (hx1 : x≤1) (hBudget : C*n≤x/32) :
    let d := Real.exp (-x)
    d+(1-d)*Real.exp (-10) +
      (n:ℝ)*(Real.exp C-1)*(Real.exp C)^(n-1) ≤1-x/8 := by
  intro d
  have hGap : x/2≤1-d := source_exp_geo_denominator x hx hx1
  have hE10 : Real.exp (-10)≤1/2 := by
    have he := Real.exp_le_exp.mpr (show (-10:ℝ)≤-1 by norm_num)
    have h1 : (1:ℝ)+1≤Real.exp 1 := Real.add_one_le_exp 1
    have h2 : (2:ℝ)≤Real.exp 1 := by linarith
    have h3 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2
    have h4 : Real.exp (-1)≤1/2 := by
      rw [Real.exp_neg,←one_div]
      exact h3
    exact he.trans h4
  have hGap2 : x/4≤(1-d)*(1-Real.exp (-10)) := by
    have H := mul_le_mul hGap (show (1/2:ℝ)≤1-Real.exp (-10) by linarith)
      (show (0:ℝ)≤1/2 by norm_num) (show 0≤1-d by linarith)
    linarith
  have hCN : 0≤C*(n:ℝ) := by positivity
  have hC0 : C≤C*(n:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (show (1:ℝ)≤n by exact_mod_cast hn) hC
  have hExpC := source_exp_difference_small C hC (by linarith)
  have hRange := source_exp_difference_small (C*n) hCN (by linarith)
  have hPow : (Real.exp C)^(n-1)≤2 := by
    rw [←Real.exp_nat_mul]
    have H : ((n-1:ℕ):ℝ)*C≤C*(n:ℝ) := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hC
    linarith [Real.exp_le_exp.mpr H]
  have hDiff : 0≤Real.exp C-1 := by
    have h := Real.exp_le_exp.mpr hC
    rw [Real.exp_zero] at h
    linarith
  have H₁ : (n:ℝ)*(Real.exp C-1)*(Real.exp C)^(n-1)≤ (n:ℝ)*(2*C)*2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hExpC (Nat.cast_nonneg _)) hPow (by positivity) (by positivity)
  have H₂ : (n:ℝ)*(2*C)*2≤x/8 := by linarith
  nlinarith [H₁.trans H₂]

theorem source_block_shifted_row_contraction
    (P S : Finset ℕ) (T n : ℕ) (hT : 2≤T) (hn : 1≤n)
    (H : ∀ p,p∈P ↔ p.Prime ∧ p≤T)
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) [Fintype (Pratt.PrattFKLState P)]
    (e A μ : ℝ) (he : 0<e) (he1 : e≤1) (hA : 0≤A) (hμ : 0<μ)
    (b : Pratt.PrattFKLState P)
    (hCheap : (∑' v : SmoothHistory P hP n b,
      if sourceCappedWordCost A (smoothHistoryWord hP n b v)≤μ*n
      then smoothHistoryWeight hP n b v else 0)≤ENNReal.ofReal (Real.exp (-10)))
    (hx : e*μ*n≤1)
    (hC : (56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e)≤e*μ/32) :
    (∑ t : ShiftHistory P S hP n b,shiftWordWeight (1+e) (shiftHistoryWord hP n b t))≤
      ENNReal.ofReal (1-e*μ*n/8) := by
  let C := (56/5:ℝ)*Real.exp (-e*Real.log T)/(Real.log T*e)
  let d := Real.exp (-e*μ*n)
  have hL : 0<Real.log T := Real.log_pos (by exact_mod_cast (show 1<T by omega))
  have hC0 : 0≤C := by dsimp [C]; positivity
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hx0 : 0<e*μ*n := by positivity
  have hC' : C*n≤ e*μ*n/32 := by linarith [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α:=ℝ) n)]
  have hd1 : d≤1 := by
    dsimp [d]
    apply Real.exp_le_one_iff.mpr
    linarith
  have hb := source_fixed_start_shifted_block_bound P S T n hT H hP hS e A μ he he1 hA hμ.le b hCheap
  refine hb.trans ?_
  change ENNReal.ofReal (d+(1-d)*Real.exp (-10))+
    (n:ℝ≥0∞)*ENNReal.ofReal (Real.exp C-1)*(ENNReal.ofReal (Real.exp C))^(n-1)≤_
  have hD0 : 0≤Real.exp C-1 := by
    have H := Real.exp_le_exp.mpr hC0
    rw [Real.exp_zero] at H
    linarith
  have hDd : 0≤d+(1-d)*Real.exp (-10) :=
    add_nonneg (Real.exp_nonneg _) (mul_nonneg (sub_nonneg.mpr hd1) (Real.exp_nonneg _))
  rw [←ENNReal.ofReal_pow (Real.exp_nonneg _),←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add hDd (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hdeq : d=Real.exp (-(e*μ*n)) := by dsimp [d]; congr 1; ring
  rw [hdeq]
  exact source_block_contraction_numeric C (e*μ*n) n hn hC0 hx0 hx hC'

#print axioms source_block_shifted_row_contraction
end
end QuantitativePratt
