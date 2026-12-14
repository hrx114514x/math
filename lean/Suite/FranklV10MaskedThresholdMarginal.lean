import Suite.FranklV10MaskedThresholdProbability
import Suite.FranklV10MaskedInfoDigit

namespace FranklV10MaskedThresholdMarginal
open Finset FranklV10MaskedConcreteChain FranklV10MaskedInfoDigit FranklV10MaskedThreshold
open FranklV10MaskedThresholdProcess FranklV10MaskedThresholdActual
noncomputable section

theorem next_stage_forget (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ) (k : ℕ)
    (F : History k→History k→ℝ) :
    (∑ u : History (k+1),∑ v : History (k+1),samplePair x b (k+1) u v*F u.1 v.1) =
      ∑ u : History k,∑ v : History k,samplePair x b k u v*F u v := by
  change (∑ u : History k×Bool,∑ v : History k×Bool,
    (samplePair x b k u.1 v.1*thresholdCell (x k u.1) (b k) u.2 v.2)*F u.1 v.1)=_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp_rw [mul_right_comm (samplePair x b k u v),←mul_sum,thresholdCell_sum,mul_one]

def excessAt (k : ℕ) {n : ℕ} (u v : History n) : ℝ :=
  if historyDigit n u k=true ∧ historyDigit n v k=false then 1 else 0

/-- Checking excess inclusion at an early coordinate can be done from
the entire joint history; averaging over later draws preserves its
exact probability. -/
theorem terminal_excess_probability (x : (k : ℕ)→History k→ℝ) (b : ℕ→ℝ) {k n : ℕ}
    (hn : k<n) :
    (∑ u : History n,∑ v : History n,samplePair x b n u v*excessAt k u v) =
      ∑ u : History k,sampleLeft x k u*max (x k u-b k) 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k=n
    · subst n
      have hdig (u : History (k+1)) : historyDigit (k+1) u k=u.2 := by
        change (if k=k then u.2 else historyDigit k u.1 k)=_
        simp
      have hex (u v : History (k+1)) :
          excessAt k u v=(if u.2=true ∧ v.2=false then 1 else 0) := by
        unfold excessAt
        rw [hdig,hdig]
      simp_rw [hex]
      change (∑ u : History k×Bool,∑ v : History k×Bool,
        (samplePair x b k u.1 v.1*thresholdCell (x k u.1) (b k) u.2 v.2)*
          (if u.2=true ∧ v.2=false then 1 else 0))=_
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro u _
      simp_rw [Fintype.sum_prod_type]
      rw [sum_comm]
      simp_rw [Fintype.sum_bool]
      simp only [Bool.true_eq_false,Bool.false_eq_true,not_false_eq_true,and_self,and_false,false_and,
        if_true,if_false,mul_zero,mul_one,add_zero,zero_add,threshold_excess,←sum_mul,sample_left_law]
    · have hkn' : k<n := by omega
      have hdig (u : History (n+1)) : historyDigit (n+1) u k=historyDigit n u.1 k := by
        change (if k=n then u.2 else historyDigit n u.1 k)=_
        rw [if_neg hkn]
      have he (u v : History (n+1)) : excessAt k u v=excessAt k u.1 v.1 := by
        unfold excessAt
        rw [hdig,hdig]
      simp_rw [he]
      rw [next_stage_forget,ih hkn']

end
end FranklV10MaskedThresholdMarginal
#print axioms FranklV10MaskedThresholdMarginal.terminal_excess_probability
