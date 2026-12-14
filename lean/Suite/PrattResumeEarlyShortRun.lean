import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic

namespace Pratt
noncomputable section
set_option maxHeartbeats 2300000

def prattEarlyShortLink (q r : ℕ) : Prop :=
  q.Prime ∧ r.Prime ∧ ∃ m : ℕ, 0<m ∧ r=m*q+1 ∧
    Real.log m < (Real.log q)^((3:ℝ)/4)

inductive PrattEarlyShortRun : ℕ → ℕ → ℕ → Prop where
  | empty (q : ℕ) : PrattEarlyShortRun q q 0
  | step {q r p j : ℕ} : prattEarlyShortLink q r →
      PrattEarlyShortRun r p j → PrattEarlyShortRun q p (j+1)

theorem pratt_early_short_link_quarter {q r : ℕ} (h : prattEarlyShortLink q r) :
    (Real.log r)^((1:ℝ)/4)≤(Real.log q)^((1:ℝ)/4)+1 := by
  obtain ⟨hq,hr,m,hm,hEq,hshort⟩ := h
  have hqQ : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hmQ : (0:ℝ)<m := by exact_mod_cast hm
  have hrQ : (0:ℝ)<r := by exact_mod_cast hr.pos
  have hu : 0≤Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  have hv : 0≤Real.log r := Real.log_nonneg (by exact_mod_cast hr.one_lt.le)
  have hR : r≤2*(m*q) := by
    rw [hEq,two_mul]
    have H := Nat.mul_pos hm hq.pos
    omega
  have hLog : Real.log r≤Real.log 2+Real.log m+Real.log q := by
    have H := Real.log_le_log hrQ (show (r:ℝ)≤(2:ℝ)*((m:ℝ)*(q:ℝ)) by exact_mod_cast hR)
    rw [Real.log_mul (by norm_num) (mul_ne_zero hmQ.ne' hqQ.ne'),
      Real.log_mul hmQ.ne' hqQ.ne'] at H
    linarith
  let u := (Real.log q)^((1:ℝ)/4)
  let v := (Real.log r)^((1:ℝ)/4)
  have hu0 : 0≤u := Real.rpow_nonneg hu _
  have hv0 : 0≤v := Real.rpow_nonneg hv _
  have hu3 : u^3=(Real.log q)^((3:ℝ)/4) := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul hu]
    norm_num
  have hu4 : u^4=Real.log q := by
    unfold u
    rw [← Real.rpow_natCast,← Real.rpow_mul hu]
    norm_num
  have hv4 : v^4=Real.log r := by
    unfold v
    rw [← Real.rpow_natCast,← Real.rpow_mul hv]
    norm_num
  have hTwo : Real.log 2≤1 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at H ⊢
    exact H
  rw [← hu3] at hshort
  rw [← hu4,← hv4] at hLog
  have hh : v^4≤(u+1)^4 := by
    nlinarith only [hLog,hshort,hTwo,hu0,sq_nonneg u,pow_nonneg hu0 3]
  change v≤u+1
  exact (pow_le_pow_iff_left₀ hv0 (by positivity) (by decide : (4:ℕ)≠0)).mp hh

/-- Source (254) with an explicit universal constant 1. -/
theorem pratt_early_short_run_quarter {q p j : ℕ} (h : PrattEarlyShortRun q p j) :
    (Real.log p)^((1:ℝ)/4)≤(Real.log q)^((1:ℝ)/4)+j := by
  induction h with
  | empty q => simp
  | step hstep htail ih =>
    have h := pratt_early_short_link_quarter hstep
    push_cast
    linarith only [h,ih]

#print axioms pratt_early_short_run_quarter
end
end Pratt
