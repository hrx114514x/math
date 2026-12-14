import Suite.PrattV40QuantitativeLogStarTower
import Suite.PrattV40QuantitativeGeometricStageCap

namespace QuantitativePratt
open Filter Classical
noncomputable section

theorem source_next_stage_under_three_exp (A : ℝ) (hA : 30 ≤ A) :
    ((nextPrattStageBase A:ℝ)^5) ≤ Real.exp (Real.exp (Real.exp A)) := by
  let E := Real.exp (10*A)
  let X := Real.exp E
  have hE1 : 31 ≤ E := by
    dsimp [E]
    linarith [Real.add_one_le_exp (10*A)]
  have hX1 : 1 ≤ X := (Real.one_le_exp_iff).mpr (by linarith)
  have hCeil : (nextPrattStageBase A:ℝ) ≤ 2*X := by
    have H : (nextPrattStageBase A:ℝ) < X+1 :=
      Nat.ceil_lt_add_one (Real.exp_nonneg _)
    linarith
  have hLog32 : Real.log 32 ≤ 31 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (32:ℝ))]
  have hEA : 10*A+Real.log 6 ≤ Real.exp A := by
    have H := Real.pow_div_factorial_le_exp A (by linarith : 0 ≤ A) 3
    norm_num at H
    have h3 : 6*(10*A+5) ≤ A^3 := by
      nlinarith [mul_nonneg (show 0 ≤ A-30 by linarith) (show 0 ≤ A^2+30*A+830 by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (6:ℝ))]
  have hBig : 6*E ≤ Real.exp (Real.exp A) := by
    dsimp only [E]
    rw [← Real.exp_log (by norm_num : 0 < (6:ℝ)),← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (2*X)^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hCeil 5
    _ = Real.exp (Real.log 32+5*E) := by
      rw [mul_pow,Real.exp_add,Real.exp_log (by norm_num)]
      dsimp only [X]
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem source_stage_caps_under_log_star_tower (A₀ : ℝ) (hA₀ : 2 ≤ A₀) :
    ∀ j : ℕ, prattStageCap A₀ (j+4) ≤
      sourceLogStarTower (sourceLogStar (prattStageCap A₀ 4)+3*j) := by
  have h1 : 1 ≤ A₀ := by linarith
  intro j
  induction j with
  | zero => exact (Nat.find_spec (sourceLogStar_exists (prattStageCap A₀ 4)))
  | succ j ih =>
    have hA : 30 ≤ prattStageCap A₀ (j+4) := by
      have H := prattStageCap_growth A₀ h1 (j+4)
      have hP : (16:ℝ) ≤ 2^(j+4) := by
        rw [pow_add]
        have hz : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
        norm_num
        linarith
      linarith [(mul_le_mul_of_nonneg_right hP (show 0 ≤ A₀ by linarith)).trans H]
    let w := sourceLogStar (prattStageCap A₀ 4)+3*j
    have h := source_next_stage_under_three_exp (prattStageCap A₀ (j+4)) hA
    have hG : prattStageCap A₀ (j+1+4) ≤ sourceLogStarTower (w+3) := by
      rw [show j+1+4 = (j+4)+1 by omega]
      change (nextPrattStageBase (prattStageCap A₀ (j+4)):ℝ)^5 ≤ _
      refine h.trans ?_
      have H := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ih))
      change Real.exp (Real.exp (Real.exp (prattStageCap A₀ (j+4)))) ≤
        Real.exp (Real.exp (Real.exp (sourceLogStarTower w)))
      exact H
    convert hG using 2 <;> dsimp [w] <;> omega

theorem source_fourth_power_le_exp {x : ℝ} (hx : 30 ≤ x) : x^4 ≤ Real.exp x := by
  have H := Real.pow_div_factorial_le_exp x (by linarith : 0 ≤ x) 6
  norm_num at H
  have HH : 720*x^4 ≤ x^6 := by
    nlinarith [mul_nonneg (show 0 ≤ x^2-720 by nlinarith) (pow_nonneg (by linarith : 0 ≤ x) 4)]
  linarith

/-- Actual tower scale at the manuscript's chosen j=floor(F/10). -/
theorem source_geometric_stage_below_log_fourth_root (A₀ : ℝ) (hA₀ : 2 ≤ A₀) :
    ∀ᶠ T : ℝ in atTop,
      prattStageCap A₀ (sourceLogStar T/10) ≤ (Real.log T)^(1/4:ℝ) := by
  let B := sourceLogStar (prattStageCap A₀ 4)
  filter_upwards [sourceLogStar_eventually_large (10*B+50),eventually_ge_atTop (2:ℝ)] with T hF hT
  let F := sourceLogStar T
  let j := F/10
  have hj : 4 ≤ j := by dsimp only [j]; omega
  let u := j-4
  have he : u+4=j := by omega
  have hA : 30 ≤ prattStageCap A₀ j := by
    have H := prattStageCap_growth A₀ (by linarith) j
    have hP : (16:ℝ) ≤ 2^j := by
      exact (by norm_num : (16:ℝ)=2^(4:ℕ)) ▸ pow_le_pow_right₀ (by norm_num) hj
    linarith [(mul_le_mul_of_nonneg_right hP (show 0 ≤ A₀ by linarith)).trans H]
  have H := source_stage_caps_under_log_star_tower A₀ hA₀ u
  rw [he] at H
  let W := B+3*u
  have hW : W+2 < F := by dsimp only [W,u,j]; omega
  have hFT : sourceLogStarTower (W+2) < T := by
    exact lt_of_not_ge (fun H => (not_le_of_gt hW) (sourceLogStar_le_iff.mpr H))
  have hRt : sourceLogStarTower (W+1) ≤ Real.log T := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < T)).mpr
    exact hFT.le
  have hPow : (prattStageCap A₀ j)^4 ≤ Real.log T :=
    (source_fourth_power_le_exp hA).trans ((Real.exp_le_exp.mpr H).trans hRt)
  have hp := Real.rpow_le_rpow (show 0 ≤ (prattStageCap A₀ j)^4 by positivity) hPow
    (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ prattStageCap A₀ j)] at hp
  norm_num at hp
  exact hp

#print axioms source_geometric_stage_below_log_fourth_root
end
end QuantitativePratt
