import Suite.PrattResumeTinyIndexCover
import Suite.PrattResumeTinyParameters
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- Connects the true prime cutoff Y=floor sqrt(ℓ) to the actual
    logarithmic multiplier band and to the tiny prefactor estimate. -/
theorem pratt_tiny_local_window (L b : ℝ)
    (hL : 4≤L) (hb : 1≤b)
    (hU : 15616*Real.log 2≤Real.log L)
    (hC : 64*b≤L^3) :
    let Y := ⌊Real.sqrt L⌋₊
    ∃ N : ℕ, 0<Y ∧ 3904*Real.log 2≤Real.log (Y:ℝ) ∧
      prattScale N≤2*b*Real.log L ∧
      4*((prattScale N/prattScale 0)^(1/4:ℝ))^2≤L^2 ∧
      ∀ m : ℕ,2≤m → Real.log (m:ℝ)≤2*b*Real.log L →
        m∈(Finset.range (N+1)).biUnion
          (fun i=>if prattScale i≤(8*b)*Real.log (Y:ℝ) then prattMultiplierIndex i else ∅) := by
  dsimp only
  let Y := ⌊Real.sqrt L⌋₊
  let U := Real.log L
  let V := 2*b*U
  have hLp : 0<L := by linarith
  have hlog₂ : (1/2:ℝ)≤Real.log 2 := by
    have H := prattScale_half_le 0
    simpa [prattScale] using H
  have hlogp : 0<Real.log 2 := by linarith
  have hUp : 0<U := (mul_pos (by norm_num) hlogp).trans_le hU
  have hs : 2≤Real.sqrt L := (Real.le_sqrt (by norm_num) hLp.le).mpr (by norm_num; exact hL)
  have hsf : Real.sqrt L<(Y:ℝ)+1 := Nat.lt_floor_add_one _
  have hYp : 0<Y := by exact_mod_cast (show (0:ℝ)<(Y:ℝ) by linarith only [hs,hsf])
  have hY : U/4≤Real.log (Y:ℝ) := by
    have H : Real.sqrt L/2≤(Y:ℝ) := by linarith only [hs,hsf]
    have H' := Real.log_le_log (by positivity : 0<Real.sqrt L/2) H
    rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt hLp.le] at H'
    change U/2-Real.log 2≤Real.log (Y:ℝ) at H'
    change 15616*Real.log 2≤U at hU
    linarith only [H',hU,hlogp]
  have hY' : 3904*Real.log 2≤Real.log (Y:ℝ) := by change 15616*Real.log 2≤U at hU; linarith only [hY,hU]
  have hV₀ : Real.log 2≤V := by
    unfold V
    have H := mul_le_mul_of_nonneg_right hb hUp.le
    change 15616*Real.log 2≤U at hU
    linarith only [H,hU,hUp,hlogp]
  have hV₁ : V≤8*b*Real.log (Y:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hY (show 0≤8*b by linarith)
    unfold V
    nlinarith only [H]
  obtain ⟨N,hN,HH⟩:=pratt_multiplier_local_cover V (8*b) Y hV₀ hV₁
  refine ⟨N,hYp,hY',hN,?_,HH⟩
  let R := prattScale N/prattScale 0
  have hRp : 0≤R := div_nonneg (prattScale_pos _).le (prattScale_pos _).le
  have hR : R≤4*b*U := by
    unfold R
    apply (div_le_iff₀ (prattScale_pos _)).mpr
    have H := mul_le_mul_of_nonneg_left (prattScale_half_le 0) (show 0≤4*b*U by positivity)
    unfold V at hN
    nlinarith only [H,hN]
  have hUL : U≤L := (Real.log_le_sub_one_of_pos hLp).trans (sub_le_self _ zero_le_one)
  have hRL : R≤(L^2/4)^2 := by
    have H := mul_le_mul_of_nonneg_left hUL (show 0≤4*b by linarith)
    have H' := mul_le_mul_of_nonneg_right hC hLp.le
    nlinarith only [hR,H,H']
  have HP := Real.rpow_le_rpow hRp hRL (by norm_num : (0:ℝ)≤1/2)
  rw [←Real.rpow_natCast_mul (show 0≤L^2/4 by positivity),
    show ((2:ℕ):ℝ)*((1:ℝ)/2)=1 by norm_num,Real.rpow_one] at HP
  change 4*(R^(1/4:ℝ))^2≤L^2
  rw [←Real.rpow_natCast,←Real.rpow_mul hRp,
     show (1/4:ℝ)*((2:ℕ):ℝ)=1/2 by norm_num]
  linarith only [HP]

#print axioms pratt_tiny_local_window
end
end Pratt
