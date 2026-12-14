import Suite.PrattResumePressureExplicitInputs

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2700000

theorem pratt_early_discrete_abel (C w : ℕ→ℝ) (a n : ℕ) :
    (∑ i∈Finset.range n,(C (a+i+1)-C (a+i))*w (a+i+1)) =
      C (a+n)*w (a+n)-C a*w a +
        ∑ i∈Finset.range n,C (a+i)*(w (a+i)-w (a+i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    simp only [Nat.add_succ]
    ring

theorem pratt_progression_count_step (y q : ℕ) :
    (prattProgressionPrimeCount (y+1) q:ℝ)-(prattProgressionPrimeCount y q:ℝ)=
      if (y+1).Prime ∧ (y+1)%q=1 then 1 else 0 := by
  classical
  have hI : Finset.Icc 1 (y+1)=insert (y+1) (Finset.Icc 1 y) := by
    ext p
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  unfold prattProgressionPrimeCount
  rw [hI,Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_not_mem (fun h=>by have H := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega)]
    push_cast
    ring
  · ring

def prattEarlyProgressionWeighted (q a n : ℕ) (w : ℕ→ℝ) : ℝ :=
  ∑ i∈Finset.range n, if (a+i+1).Prime ∧ (a+i+1)%q=1 then w (a+i+1) else 0

def prattEarlyAbelModel (C w : ℕ→ℝ) (a n : ℕ) : ℝ :=
  C (a+n)*w (a+n)-C a*w a + ∑ i∈Finset.range n,C (a+i)*(w (a+i)-w (a+i+1))

/-- Actual finite weighted progression row in the exact natural interval
(a,a+n]. No continuum approximation or sieve is used in this identity. -/
theorem pratt_early_progression_abel (q a n : ℕ) (w : ℕ→ℝ) :
    prattEarlyProgressionWeighted q a n w =
      prattEarlyAbelModel (fun y=>(prattProgressionPrimeCount y q:ℝ)) w a n := by
  unfold prattEarlyProgressionWeighted prattEarlyAbelModel
  rw [← pratt_early_discrete_abel (fun y=>(prattProgressionPrimeCount y q:ℝ)) w a n]
  apply Finset.sum_congr rfl
  intro i _
  rw [pratt_progression_count_step]
  split_ifs <;> ring

/-- Weighted error in replacing the actual progression count by its P
model, for every positively weighted decreasing finite row. Lower and
upper endpoint contributions are retained separately. -/
theorem pratt_early_progression_abel_error (q a n : ℕ) (M w : ℕ→ℝ) (δ : ℝ)
    (he : ∀ j≤n, |(prattProgressionPrimeCount (a+j) q:ℝ)-M (a+j)|≤δ*M (a+j))
    (hw : ∀ j≤n,0≤w (a+j)) (hW : ∀ j<n,w (a+j+1)≤w (a+j)) :
    |prattEarlyProgressionWeighted q a n w-prattEarlyAbelModel M w a n|≤
       δ*(M (a+n)*w (a+n)+M a*w a+
         ∑ i∈Finset.range n,M (a+i)*(w (a+i)-w (a+i+1))) := by
  let C (j : ℕ) := (prattProgressionPrimeCount j q:ℝ)
  let f (i : ℕ) := (C (a+i)-M (a+i))*(w (a+i)-w (a+i+1))
  have h0 : |C a-M a|≤δ*M a := by simpa using he 0 (Nat.zero_le n)
  have hh0 : 0≤w a := by simpa using hw 0 (Nat.zero_le n)
  have hE : prattEarlyProgressionWeighted q a n w-prattEarlyAbelModel M w a n =
      (C (a+n)-M (a+n))*w (a+n)-(C a-M a)*w a+∑ i∈Finset.range n,f i := by
    rw [pratt_early_progression_abel]
    unfold prattEarlyAbelModel f C
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hE]
  calc
    _ ≤ |(C (a+n)-M (a+n))*w (a+n)-(C a-M a)*w a|+|∑ i∈Finset.range n,f i| := abs_add_le _ _
    _ ≤ (|(C (a+n)-M (a+n))*w (a+n)|+|(C a-M a)*w a|)+∑ i∈Finset.range n,|f i| :=
      add_le_add (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((C (a+n)-M (a+n))*w (a+n)) (-((C a-M a)*w a))) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (δ*M (a+n)*w (a+n)+δ*M a*w a)+
        ∑ i∈Finset.range n,δ*M (a+i)*(w (a+i)-w (a+i+1)) := by
      apply add_le_add
      · rw [abs_mul,abs_of_nonneg (hw n le_rfl),abs_mul,abs_of_nonneg hh0]
        exact add_le_add (mul_le_mul_of_nonneg_right (he n le_rfl) (hw n le_rfl))
          (mul_le_mul_of_nonneg_right h0 hh0)
      · apply Finset.sum_le_sum
        intro i hi
        have H := Finset.mem_range.mp hi
        unfold f
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hW i H))]
        exact mul_le_mul_of_nonneg_right (he i H.le) (sub_nonneg.mpr (hW i H))
    _ = _ := by simp_rw [mul_assoc δ]; rw [← Finset.mul_sum]; ring

#print axioms pratt_early_progression_abel
#print axioms pratt_early_progression_abel_error
end
end Pratt
