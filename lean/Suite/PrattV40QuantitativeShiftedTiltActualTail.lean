import Suite.PrattV40QuantitativeShiftedCheapTally
import Suite.PrattV40QuantitativeShiftedSmallRowNumerics

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_shifted_tilt_actual_tail
    {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (s A μ C : ℝ) (hA : 0≤A) (hμ : 0<μ) (hC : 0≤C)
    (B : ℕ) (hB : 1≤B) (hCB : C*B≤Real.exp (-10)/100)
    (hU : ∀ b : Pratt.PrattFKLState P,∀ n,
      (∑ u : ShiftHistory P S hP n b,shiftWordWeight s (shiftHistoryWord hP n b u))≤
        (ENNReal.ofReal (Real.exp C))^n)
    (hCheap : ∀ b : Pratt.PrattFKLState P,
      (∑ u : ShiftHistory P S hP B b,
        if sourceCappedWordCost A (shiftHistoryWord hP B b u)≤μ*B
        then shiftWordWeight s (shiftHistoryWord hP B b u) else 0)≤ENNReal.ofReal (Real.exp (-9)))
    (k r : ℕ) (hk : 1≤k) (hr : r<B) (b : Pratt.PrattFKLState P) :
    (∑ t : ShiftHistory P S hP (r+k*B) b,
      if sourceFullWordLog (shiftHistoryWord hP (r+k*B) b t)≤ μ/4*(r+k*B:ℕ)
      then shiftWordWeight s (shiftHistoryWord hP (r+k*B) b t) else 0)≤
      ENNReal.ofReal (Real.exp (-((k:ℝ)/2))) := by
  let E (l : List ℕ) := sourceCappedWordCost A l≤μ*B
  let U := ENNReal.ofReal (Real.exp C)
  let θ := ENNReal.ofReal (Real.exp 4)
  let D := ENNReal.ofReal (Real.exp (-9))
  let w (t : ShiftHistory P S hP (r+k*B) b) := shiftHistoryWord hP (r+k*B) b t
  let z (t : ShiftHistory P S hP (r+k*B) b) := shiftWordWeight s (w t)
  let σ := ENNReal.ofReal (Real.exp (-2*k))
  have hpows (x : ℝ) (a : ℕ) :
      (ENNReal.ofReal (Real.exp x))^a = ENNReal.ofReal (Real.exp ((a:ℝ)*x)) := by
    rw [Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_nonneg _)]
  have hSingle (t : ShiftHistory P S hP (r+k*B) b) :
      (if sourceFullWordLog (w t)≤μ/4*(r+k*B:ℕ) then z t else 0)≤
       σ*(z t*θ^(sourceBlockTally B E k (w t))) := by
    split
    · rename_i ht
      have hM := source_budget_forces_cheap_half B hB A μ hA hμ k r hk hr (w t)
        (shiftHistoryWord_length hP _ b t) ht
      have hc : (k:ℝ)≤2*(sourceBlockTally B E k (w t):ℝ) := by exact_mod_cast hM
      have hAt : 1≤σ*θ^(sourceBlockTally B E k (w t)) := by
        dsimp [σ,θ]
        rw [hpows,←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add,←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by
          rw [←Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith))
      calc
        _ = z t*1 := (mul_one _).symm
        _ ≤ z t*(σ*θ^(sourceBlockTally B E k (w t))) := mul_le_mul_left' hAt _
        _ = _ := by ac_rfl
    · exact zero_le _
  have hM := source_shift_block_tilt_bound hP s B E θ U D hU hCheap k r b
  have H : (∑ t : ShiftHistory P S hP (r+k*B) b,
      if sourceFullWordLog (w t)≤μ/4*(r+k*B:ℕ) then z t else 0)≤
      σ*((U^B+θ*D)^k*U^r) := by
    refine (Finset.sum_le_sum (fun t _=>hSingle t)).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_left' hM σ
  refine H.trans ?_
  have hNum := (source_shifted_small_row_numerics C hC B hB hCB).1
  have hTilt : U^B+θ*D ≤ 2 := by
    dsimp [U,θ,D]
    rw [hpows,←ENNReal.ofReal_mul (Real.exp_nonneg _),
      ←ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    have h₂ : ENNReal.ofReal (2:ℝ) = (2:ℝ≥0∞) := by norm_num
    rw [←h₂]
    exact ENNReal.ofReal_le_ofReal (by rwa [mul_comm (B:ℝ)])
  have hRem : U^r≤2 := by
    have hRB : (r:ℝ)*C ≤ (B:ℝ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hC
    have h₀ : U^r≤U^B := by
      dsimp [U]
      rw [hpows,hpows]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hRB)
    exact h₀.trans (le_self_add.trans hTilt)
  refine (mul_le_mul_left' (mul_le_mul' (pow_le_pow_left' hTilt k) hRem) σ).trans ?_
  have hnum : (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  have hlog : Real.log 2 ≤ (3/4:ℝ) := by linarith [Real.log_two_lt_d9]
  have hK : (1:ℝ)≤k := by exact_mod_cast hk
  have h2ENN : (2:ℝ≥0∞)=ENNReal.ofReal (Real.exp (Real.log 2)) := by simp [Real.exp_log (by norm_num : (0:ℝ)<2)]
  dsimp [σ]
  rw [h2ENN,hpows,←ENNReal.ofReal_mul (Real.exp_nonneg _),←ENNReal.ofReal_mul (Real.exp_nonneg _),
    ←Real.exp_add,←Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0≤(k:ℝ) by positivity)]))

#print axioms source_shifted_tilt_actual_tail
end
end QuantitativePratt
