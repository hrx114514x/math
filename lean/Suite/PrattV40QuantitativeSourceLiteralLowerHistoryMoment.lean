import Suite.PrattV40QuantitativeSourceLiteralLowerRowMoment
import Suite.PrattV40QuantitativeHistorySplitWords
import Suite.PrattV40QuantitativeShiftedRankinCountTransfer

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_smooth_reciprocal_history_moment {P : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P) (k : ℕ) (b : Pratt.PrattFKLState P) :
    (∑' t : SmoothHistory P hP k b,smoothHistoryWeight hP k b t*smoothHistoryWeight hP k b t)
      ≤ (ENNReal.ofReal (3/8:ℝ))^k := by
  induction k generalizing b with
  | zero => simp [SmoothHistory,smoothHistoryWeight]
  | succ k ih =>
    change (∑' t : Σ u : SmoothChoice P hP b,SmoothHistory P hP k (smoothChoiceNext u),
      (smoothChoiceWeight t.1*smoothHistoryWeight hP k (smoothChoiceNext t.1) t.2)*
        (smoothChoiceWeight t.1*smoothHistoryWeight hP k (smoothChoiceNext t.1) t.2))
          ≤ (ENNReal.ofReal (3/8:ℝ))^(k+1)
    simp_rw [mul_mul_mul_comm (smoothChoiceWeight _),ENNReal.tsum_sigma',
      ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum (fun u=>mul_le_mul_left' (ih (smoothChoiceNext u)) _)).trans ?_
    rw [ENNReal.tsum_mul_right,pow_succ']
    exact mul_le_mul_right' (source_smooth_reciprocal_row_moment hP h2 b) _

def sourceLiteralShortLogRate : ℝ≥0∞ := ENNReal.ofReal (Real.exp (4/5)) * (ENNReal.ofReal (3/8:ℝ))

theorem source_literal_short_log_rate_lt_one : sourceLiteralShortLogRate<1 := by
  have h1 : Real.log (3/4:ℝ) ≤ -1/4 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3/4 by norm_num)]
  have h2 : Real.log (4/3:ℝ) ≥ 1/4 := by
    rw [show (4/3:ℝ)=(3/4)⁻¹ by norm_num,Real.log_inv]
    linarith
  have h3 : (4/5:ℝ)<Real.log (8/3) := by
    rw [show (8/3:ℝ)=2*(4/3) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    have h32 : (1/3:ℝ) ≤ Real.log (3/2:ℝ) := by
      rw [show (3/2:ℝ)=(2/3)⁻¹ by norm_num,Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2/3 by norm_num)]
    have hTwo : (7/12:ℝ) ≤ Real.log (2:ℝ) := by
      rw [show (2:ℝ)=(4/3)*(3/2) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith
    linarith
  have hp : Real.exp (4/5) < (8/3:ℝ) := (Real.lt_log_iff_exp_lt (by norm_num)).1 h3
  unfold sourceLiteralShortLogRate
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

theorem source_actual_short_log_mass {P : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P) (k : ℕ) (b : Pratt.PrattFKLState P) :
    (∑' t : SmoothHistory P hP k b,
      if sourceFullWordLog (smoothHistoryWord hP k b t) < (4/5:ℝ)*k then
        smoothHistoryWeight hP k b t else 0)
      ≤ sourceLiteralShortLogRate^k := by
  let c := ENNReal.ofReal (Real.exp ((4/5:ℝ)*k))
  have hc (t : SmoothHistory P hP k b) (ht : sourceFullWordLog (smoothHistoryWord hP k b t)<(4/5:ℝ)*k) :
      (1:ℝ≥0∞) ≤ c*smoothHistoryWeight hP k b t := by
    rw [smoothHistoryWeight_eq_reciprocal]
    dsimp only [c]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Pratt.wordMultiplier]
    let w := smoothHistoryWord hP k b t
    have hp (m : ℕ) (hm : m ∈ w) : 0<m := (show 0<2 by decide).trans_le
      (smoothHistoryWord_all_ge_two hP h2 k b t m hm)
    have hw : 0<w.prod := source_nat_prod_pos w hp
    have hw' : (0:ℝ)<w.prod := by exact_mod_cast hw
    have H := sourceFullWordLog_eq_prod w hp
    change sourceFullWordLog w<_ at ht
    rw [H] at ht
    have hExp := Real.exp_le_exp.mpr ht.le
    rw [Real.exp_log hw'] at hExp
    change 1 ≤ Real.exp ((4/5:ℝ)*k)*(1/(w.prod:ℝ))
    rw [mul_one_div,le_div_iff₀ hw',one_mul]
    exact hExp
  calc
    _ ≤ ∑' t : SmoothHistory P hP k b,c*(smoothHistoryWeight hP k b t*smoothHistoryWeight hP k b t) := by
      apply ENNReal.tsum_le_tsum
      intro t
      split_ifs with ht
      · have HH := mul_le_mul_right' (hc t ht) (smoothHistoryWeight hP k b t)
        simpa only [one_mul,mul_assoc] using HH
      · exact zero_le _
    _ ≤ c*(ENNReal.ofReal (3/8:ℝ))^k := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_left' (source_smooth_reciprocal_history_moment hP h2 k b) _
    _ = sourceLiteralShortLogRate^k := by
      rw [sourceLiteralShortLogRate,mul_pow]
      have hc' : c=(ENNReal.ofReal (Real.exp (4/5)))^k := by
        rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
        simp [c,mul_comm]
      rw [hc']

#print axioms source_actual_short_log_mass

end
end QuantitativePratt
