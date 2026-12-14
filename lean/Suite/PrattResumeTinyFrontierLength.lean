import Suite.PrattResumePathCoefficients

namespace Pratt

theorem primePathForm_pow_two_le (word : List ℕ)
    (h : ∀ m ∈ word, 2≤m) :
    2^word.length ≤ (primePathForm word).1 := by
  rw [primePathForm_leading_product]
  induction word with
  | nil => simp
  | cons m w ih =>
      have hm := h m (List.mem_cons_self ..)
      have hw := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      rw [List.length_cons,List.prod_cons,pow_succ,mul_comm]
      exact Nat.mul_le_mul hm hw

theorem primePath_doubling (word : List ℕ) (q : ℕ)
    (h : ∀ m ∈ word, 2≤m) :
    2^word.length*q≤readPrimePath q word := by
  rw [primePathForm_read]
  exact (Nat.mul_le_mul_right q (primePathForm_pow_two_le word h)).trans (Nat.le_add_right _ _)

/-- Prior to the first multiplicative frontier u^4, a tiny path has
    logarithmic length; this uses the actual affine label growth, not
    a hypothesized independent tree. -/
theorem primePath_prefrontier_length
    (word : List ℕ) (q : ℕ) (hq : 1<q) (u : ℝ) (hu : 0<u)
    (h : ∀ m ∈ word, 2≤m)
    (hR : (readPrimePath q word:ℝ)/(q:ℝ) < u^4) :
    (word.length:ℝ)*Real.log 2 < 4*Real.log u := by
  have hQp : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have HG : ((2:ℝ)^word.length)*(q:ℝ) ≤ (readPrimePath q word:ℝ) := by
    exact_mod_cast primePath_doubling word q h
  have Hr' : (2:ℝ)^word.length < u^4 := ((le_div_iff₀ hQp).mpr HG).trans_lt hR
  have H := Real.log_lt_log (show 0<(2:ℝ)^word.length by positivity) Hr'
  rw [Real.log_pow,Real.log_pow] at H
  exact H

#print axioms primePath_prefrontier_length
end Pratt
