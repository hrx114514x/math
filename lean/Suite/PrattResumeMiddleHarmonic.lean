import Suite.PrattResumeHarmonicBudget

namespace Pratt
open scoped BigOperators
noncomputable section

/-- The H/v correction summed over all moderate scales costs at most a
    constant times η. This is literal finite summation on the dyad grid. -/
theorem pratt_middle_harmonic_threshold (η L a : ℝ) (N : ℕ)
    (hη : 0≤η) (hL : 0<L) (ha : 0<a) (hU : 1≤Real.log L)
    (hN : (N:ℝ)≤4*L) :
    (∑ j ∈ Finset.Icc 1 N,η/(Real.log L*((j:ℝ)*a))) ≤ 5*η/a := by
  by_cases h : N=0
  · subst N
    simp
    positivity
  have hNp : 0<N := Nat.pos_of_ne_zero h
  have hNreal : (0:ℝ)<N := by exact_mod_cast hNp
  have hU0 : 0<Real.log L := by linarith
  have H := Real.log_le_log hNreal hN
  rw [Real.log_mul (by norm_num) hL.ne'] at H
  have hLog4 : Real.log 4≤3 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
    linarith
  have hH : 1+Real.log (N:ℝ)≤5*Real.log L := by linarith
  have hSum := (pratt_harmonic_upper N hNp).trans hH
  calc
    _ = (η/(Real.log L*a))*(∑ j ∈ Finset.Icc 1 N,1/(j:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ (η/(Real.log L*a))*(5*Real.log L) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by
      field_simp [hU0.ne',ha.ne']
      ring

#print axioms pratt_middle_harmonic_threshold
end
end Pratt
