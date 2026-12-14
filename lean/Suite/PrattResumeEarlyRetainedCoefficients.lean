import Suite.PrattResumeEarlyRetainedWordGeom

namespace Pratt
open Set Classical
open scoped BigOperators
noncomputable section

/-- Actual products of short multipliers stay small enough for the finite
large-dimensional affine sieve, including the imported initial slope. -/
theorem pratt_early_retained_affine_coefficients
    (w : ℝ) (hw : 1000000≤w) (a : ℕ) (ha : (a:ℝ)≤Real.exp (w^2))
    (u : List ℕ) (hu : ∀ m∈u,m∈prattEarlyRunSupport w)
    (hj : (u.length:ℝ)≤w^(1/32:ℝ)) :
    ((u.prod*a:ℕ):ℝ)≤Real.exp (w^3) := by
  have h1 : 1≤w := (by norm_num : (1:ℝ)≤1000000).trans hw
  have h0 := zero_lt_one.trans_le h1
  have hP : (u.prod:ℝ)≤(Real.exp (w^2))^u.length := by
    induction u with
    | nil => simp
    | cons m u ih =>
      have hM := (Finset.mem_Icc.mp (hu m List.mem_cons_self)).2
      have hMR : (m:ℝ)≤Real.exp (w^2) := (Nat.le_floor_iff (Real.exp_nonneg _)).mp hM
      have hU := ih (fun n hn=>hu n (List.mem_cons_of_mem _ hn))
        ((by simp only [List.length_cons,Nat.cast_succ] at hj; linarith) :
          (u.length:ℝ)≤w^(1/32:ℝ))
      simp only [List.prod_cons,Nat.cast_mul,List.length_cons]
      rw [pow_succ]
      rw [mul_comm ((Real.exp (w^2))^u.length) (Real.exp (w^2))]
      exact mul_le_mul hMR hU (by positivity) (Real.exp_nonneg _)
  simp only [Nat.cast_mul]
  refine (mul_le_mul hP ha (by positivity) (by positivity)).trans ?_
  rw [←pow_succ,←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hS : w^(1/32:ℝ)≤w/2 := by
    have hU : w^(1/32:ℝ)≤w^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hV : w^(1/2:ℝ)≤w/2 := by
      rw [←Real.sqrt_eq_rpow]
      have hSq := Real.sq_sqrt h0.le
      have hW : 4≤w := (by norm_num : (4:ℝ)≤1000000).trans hw
      have hT : w≤(w/2)^2 := by nlinarith only [mul_nonneg h0.le (sub_nonneg.mpr hW)]
      nlinarith only [Real.sqrt_nonneg w,hSq,hT,show 0≤w/2 by positivity]
    exact hU.trans hV
  push_cast
  calc
    ((u.length:ℝ)+1)*w^2 ≤ w*w^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

#print axioms pratt_early_retained_affine_coefficients
end
end Pratt
