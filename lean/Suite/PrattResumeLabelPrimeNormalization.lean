import Suite.PrattResumeLabelDyadicGeneralReindex

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def prattLabelPrimeShiftSupport (X : ℕ) : Finset ℕ :=
  (prattLabelDyadicShiftSupport X).filter (fun h=>(h+1).Prime)

def prattLabelDyadicPrimePlainSum (X : ℕ) (W : ℕ→ℝ) : ℝ :=
  ∑ h∈prattLabelPrimeShiftSupport X,∑ d∈h.divisors,W d

def prattLabelDyadicPrimeLogSum (X : ℕ) (W : ℕ→ℝ) : ℝ :=
  ∑ h∈prattLabelPrimeShiftSupport X,(∑ d∈h.divisors,W d)*Real.log ((h+1:ℕ):ℝ)

/-- Actual log normalization without an external prime estimate. The
normalization error is controlled by the positive log-weighted sum. -/
theorem pratt_label_dyadic_prime_normalization (X : ℕ) (hX : 1<X) (W : ℕ→ℝ) :
    |prattLabelDyadicPrimeLogSum X W/Real.log (X:ℝ)-prattLabelDyadicPrimePlainSum X W|≤
      prattLabelDyadicPrimeLogSum X (fun d=>|W d|)/(Real.log (X:ℝ))^2 := by
  let U := Real.log (X:ℝ)
  let P := prattLabelPrimeShiftSupport X
  let Wabs (h : ℕ) := ∑ d∈h.divisors,|W d|
  have hXp : 0<(X:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hX)
  have hU : 0<U := Real.log_pos (by exact_mod_cast hX)
  have hL (h : ℕ) (hh : h∈P) : U≤Real.log ((h+1:ℕ):ℝ) ∧ Real.log ((h+1:ℕ):ℝ)≤U+1 := by
    obtain ⟨_,H⟩:=Finset.mem_filter.mp (Finset.mem_filter.mp hh).1
    constructor
    · exact Real.log_le_log hXp (by exact_mod_cast H.1.le)
    · have H' := Real.log_le_log (by positivity : 0<((h+1:ℕ):ℝ))
        (show ((h+1:ℕ):ℝ)≤((2*X:ℕ):ℝ) by exact_mod_cast H.2)
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXp.ne'] at H'
      have H₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      change _≤U+1
      linarith only [H',H₂]
  have hWabs (h : ℕ) : 0≤Wabs h := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have H : prattLabelDyadicPrimeLogSum X W/U-prattLabelDyadicPrimePlainSum X W=
      ∑ h∈P,(∑ d∈h.divisors,W d)*(Real.log ((h+1:ℕ):ℝ)/U-1) := by
    unfold prattLabelDyadicPrimeLogSum prattLabelDyadicPrimePlainSum
    rw [Finset.sum_div,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun h hh=>by ring)
  change |prattLabelDyadicPrimeLogSum X W/U-prattLabelDyadicPrimePlainSum X W|≤_
  rw [H]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold prattLabelDyadicPrimeLogSum
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro h hh
  have HL : 0≤Real.log ((h+1:ℕ):ℝ)/U-1 :=
    sub_nonneg.mpr ((one_le_div hU).mpr (hL h hh).1)
  have HE : Real.log ((h+1:ℕ):ℝ)/U-1≤1/U := by
    apply (le_div_iff₀ hU).mpr
    have h := (hL h hh).2
    field_simp [hU.ne']
    push_cast at h
    linarith only [h]
  rw [abs_mul,abs_of_nonneg HL]
  calc
    _ ≤ Wabs h*(1/U) := mul_le_mul (Finset.abs_sum_le_sum_abs _ _) HE HL (hWabs h)
    _ = (Wabs h*U)/U^2 := by field_simp [hU.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hL h hh).1 (hWabs h)) (sq_nonneg _)

#print axioms pratt_label_dyadic_prime_normalization
end
end Pratt
