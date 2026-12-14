import Suite.PrattResumeEarlyActualLinks
import Suite.PrattResumePointwiseSuccessors

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3900000

def prattEarlyRealDyad (σ : ℝ) (q M : ℕ) : ℝ :=
  ∑ m∈(Finset.Ioc M (2*M)).filter (fun m=>(m*q+1).Prime),prattEarlyWeightRatio σ q (m*q+1)

theorem pratt_early_pointwise_dyad_weight_real (σ : ℝ) (hσ : 0<σ)
    (q M m : ℕ) (hq : 1<q) (hM : 1<M) (hm : M≤m) :
    prattEarlyWeightRatio σ q (m*q+1) ≤ Real.log q^σ/((M:ℝ)*Real.log M^σ) := by
  let r := m*q+1
  have hqR : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hM' : (1:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hq0 : (0:ℝ)<q := by linarith
  have hM0 : (0:ℝ)<M := by linarith
  have hMul : (M:ℝ)*(q:ℝ)≤(r:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right q hm).trans (Nat.le_add_right _ _)
  have hR0 : (0:ℝ)<r := (mul_pos hM0 hq0).trans_le hMul
  have hLog : Real.log M≤Real.log r := by
    have H := Real.log_le_log (mul_pos hM0 hq0) hMul
    rw [Real.log_mul hM0.ne' hq0.ne'] at H
    linarith [Real.log_pos hqR]
  have hLM := Real.log_pos hM'
  have hQ := Real.log_pos hqR
  have hDen : ((M:ℝ)*(q:ℝ))*Real.log M^σ≤(r:ℝ)*Real.log r^σ :=
    mul_le_mul hMul (Real.rpow_le_rpow hLM.le hLog hσ.le) (Real.rpow_nonneg hLM.le _) hR0.le
  have hX : prattEarlyWeightRatio σ q r=((q:ℝ)*Real.log q^σ)/((r:ℝ)*Real.log r^σ) := by
    unfold prattEarlyWeightRatio prattEarlyRowWeight
    rw [div_div_eq_mul_div,div_one,mul_comm,mul_one_div]
  rw [hX]
  calc
    _ ≤ ((q:ℝ)*Real.log q^σ)/(((M:ℝ)*(q:ℝ))*Real.log M^σ) :=
      div_le_div_of_nonneg_left (mul_nonneg hq0.le (Real.rpow_nonneg hQ.le _))
        (mul_pos (mul_pos hM0 hq0) (Real.rpow_pos_of_pos hLM _)) hDen
    _ = _ := by field_simp [hq0.ne']; ring

theorem pratt_early_actual_dyad_sieve_tail (σ : ℝ) (hσ : 0<σ)
    (q M : ℕ) (hq : q.Prime) (hM : 2≤M) :
    prattEarlyRealDyad σ q M≤(250000*Real.exp 2)*Real.log q^σ/(Real.log M)^(σ+1) := by
  let S := (Finset.Ioc M (2*M)).filter (fun m=>(m*q+1).Prime)
  have hM' : (1:ℝ) < (M:ℝ) := by exact_mod_cast (show 1<M by omega)
  have hM0 : (0:ℝ)<M := by linarith
  have hLog := Real.log_pos hM'
  have hq' : (1:ℝ) < (q:ℝ) := by exact_mod_cast hq.one_lt
  have hU := Real.log_pos hq'
  have hc : (S.card:ℝ)=(dyadicPrimeSuccessorCount M q:ℝ) := by
    unfold S dyadicPrimeSuccessorCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro m _
    split <;> simp_all
  calc
    _ ≤ ∑ m∈S,Real.log q^σ/((M:ℝ)*Real.log M^σ) :=
      Finset.sum_le_sum fun m hm=>pratt_early_pointwise_dyad_weight_real σ hσ q M m hq.one_lt
        (by omega) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1.le
    _ = (dyadicPrimeSuccessorCount M q:ℝ)*(Real.log q^σ/((M:ℝ)*Real.log M^σ)) := by
      rw [← hc,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((250000*Real.exp 2)*(M:ℝ)/Real.log M)*(Real.log q^σ/((M:ℝ)*Real.log M^σ)) :=
      mul_le_mul_of_nonneg_right (pratt_pointwise_successor_dyad M q hM hq)
        (div_nonneg (Real.rpow_nonneg hU.le _) (mul_nonneg hM0.le (Real.rpow_nonneg hLog.le _)))
    _ = _ := by
      rw [Real.rpow_add hLog,Real.rpow_one]
      field_simp [hLog.ne',hM0.ne',(Real.rpow_pos_of_pos hLog σ).ne']
      <;> ring

#print axioms pratt_early_actual_dyad_sieve_tail
end
end Pratt
