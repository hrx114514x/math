import Suite.PrattResumePressureLargeLowSeeds

namespace Pratt
open scoped BigOperators
noncomputable section

private def pressureIntegerHarmonic (n : ℕ) : ℝ :=
  ∑ r∈Finset.range n,((r+1:ℕ):ℝ)⁻¹

private theorem pressureIntegerHarmonic_eq (n : ℕ) :
    pressureIntegerHarmonic n = ∑ r∈Finset.Icc 1 n,(r:ℝ)⁻¹ := by
  rw [pressureIntegerHarmonic,Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun i : ℕ => (i:ℝ)⁻¹) 0 n (c:=1)]
  simp only [Nat.add_one,Nat.Ico_succ_right]

private theorem pressureIntegerHarmonic_bound (n : ℕ) :
    pressureIntegerHarmonic n≤1+Real.log (n:ℝ) := by
  induction n with
  | zero => simp [pressureIntegerHarmonic]
  | succ n ih =>
    by_cases hN : n=0
    · simp [hN,pressureIntegerHarmonic]
    have pp : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have pp1 : 0<(n:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos pp pp1)
    rw [Real.log_div pp.ne' pp1.ne'] at h
    have e : (n:ℝ)/((n:ℝ)+1)-1=-(((n:ℝ)+1)⁻¹) := by field_simp <;> ring
    rw [e] at h
    rw [pressureIntegerHarmonic,Finset.sum_range_succ]
    change pressureIntegerHarmonic n+(↑(n+1):ℝ)⁻¹≤1+Real.log (↑(n+1):ℝ)
    simp only [Nat.cast_add,Nat.cast_one]
    linarith

/-- An elementary substitute for Mertens in the early low-seed range:
the larger polynomial loss h^a is still subexponential in h. It
counts the same actual prime set once. -/
theorem pratt_critical_small_low_seed_mass (a : ℝ) (h j : ℕ) :
    prattEarlySeedReciprocal (prattCriticalSeedCutoff a h) j ≤ 1+(h:ℝ)^a := by
  classical
  let Y := prattCriticalSeedCutoff a h
  have hC : prattCriticalEarlySeeds Y j⊆Finset.Icc 1 Y := by
    intro r hr
    have H := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact Finset.mem_Icc.mpr ⟨(by decide : 1≤2).trans H.1,H.2.trans (Nat.sub_le _ _)⟩
  have E : 1≤Real.exp ((h:ℝ)^a) :=
    Real.one_le_exp_iff.mpr (Real.rpow_nonneg (by positivity) _)
  have hY1 : 1≤Y := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by simpa using E)
  have hY0 : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y from hY1)
  have hFloor : (Y:ℝ)≤Real.exp ((h:ℝ)^a) := Nat.floor_le (Real.exp_pos _).le
  have hL := Real.log_le_log hY0 hFloor
  rw [Real.log_exp] at hL
  calc
    _≤∑ r∈Finset.Icc 1 Y,1/(r:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hC (fun r _ _=>by positivity)
    _=pressureIntegerHarmonic Y := by simp only [one_div,pressureIntegerHarmonic_eq]
    _≤1+Real.log (Y:ℝ) := pressureIntegerHarmonic_bound Y
    _≤_ := add_le_add_left hL _

#print axioms pratt_critical_small_low_seed_mass
end
end Pratt
