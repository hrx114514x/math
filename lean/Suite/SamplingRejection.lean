import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Exact fair-bit rejection sampling, as in FKS sampling §7.
One round is uniform on the integers coded by a fixed-width binary word.
The finite counts below identify the first-acceptance cylinders, and the
geometric sum gives an exact category probability and a finite expected
number of rounds.  These results do not assume the oracle that constructs
the integer allocation for an original fractional matching. -/

namespace LeanSuite.SamplingRejection
open scoped BigOperators

/-- The least binary word width which covers all `A` positive slots. -/
def roundSize (A : ℕ) : ℕ := 2 ^ Nat.clog 2 A

theorem roundSize_bounds {A : ℕ} (hA : 0 < A) :
    A ≤ roundSize A ∧ roundSize A < 2*A := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  by_cases h1 : A = 1
  · subst A
    simp [roundSize]
  · have hA1 : 1 < A := by omega
    have hB : 0 < Nat.clog 2 A := Nat.clog_pos (by decide) (by omega)
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hA1
    unfold roundSize
    rw [← Nat.succ_pred_eq_of_pos hB, pow_succ, Nat.mul_comm]
    omega

/-- An interval carrying `C` integer tickets has exactly `C` accepting
outcomes, with no wraparound or extra hits. -/
theorem ticket_interval_count (A a C : ℕ) (h : a+C ≤ A) :
    Finset.Ico a (a+C) ⊆ Finset.range A ∧ (Finset.Ico a (a+C)).card = C := by
  constructor
  · intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le h)
  · simp

/-- After exactly k failed rounds, the cylinder for a category with C
tickets consists of k failed raw codes followed by one of C fixed codes. -/
theorem accepting_cylinder_count (A B C k : ℕ) :
    Fintype.card ((Fin k → Fin (B-A)) × Fin C) = (B-A)^k*C := by
  simp

/-- A geometric law assigns eventual category mass exactly C/A. This is
the sum of all mutually exclusive first-acceptance cylinders. -/
theorem exact_rejection_mass (A B C : ℕ) (hA : 0 < A) (hAB : A ≤ B) :
    (∑' k : ℕ, ((B-A : ℕ) : ℝ)^k * (C : ℝ) / (B : ℝ)^(k+1)) =
      (C : ℝ)/(A : ℝ) := by
  have hB : 0 < B := hA.trans_le hAB
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hAB' : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hf0 : 0 ≤ (1 - (A:ℝ)/(B:ℝ)) :=
    sub_nonneg.mpr ((div_le_iff₀ hB').mpr (by simpa using hAB'))
  have hf1 : 1 - (A:ℝ)/(B:ℝ) < 1 := by
    have h := div_pos hA' hB'
    linarith
  have heq (k : ℕ) : ((B-A : ℕ) : ℝ)^k * (C : ℝ) / (B : ℝ)^(k+1) =
      (1 - (A:ℝ)/(B:ℝ))^k * ((C:ℝ)/(B:ℝ)) := by
    rw [Nat.cast_sub hAB, pow_succ, show 1 - (A:ℝ)/(B:ℝ) = ((B:ℝ)-(A:ℝ))/(B:ℝ) by field_simp, div_pow]
    field_simp
  simp_rw [heq]
  rw [(summable_geometric_of_lt_one hf0 hf1).tsum_mul_right, tsum_geometric_of_lt_one hf0 hf1]
  have hh : (1 : ℝ)-(1-(A:ℝ)/(B:ℝ)) = (A:ℝ)/(B:ℝ) := by ring
  rw [hh]
  field_simp <;> ring

/-- Rejecting forever has zero limiting survival mass, including when A=B. -/
theorem rejection_survival_vanishes (A B : ℕ) (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun k : ℕ => (1-(A:ℝ)/(B:ℝ))^k) Filter.atTop (nhds 0) := by
  have hB : 0 < B := hA.trans_le hAB
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hAB' : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have h0 : 0 ≤ (1 - (A:ℝ)/(B:ℝ)) :=
    sub_nonneg.mpr ((div_le_iff₀ hB').mpr (by simpa using hAB'))
  have h1 : 1 - (A:ℝ)/(B:ℝ) < 1 := by
    have h := div_pos hA' hB'
    linarith
  exact tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

/-- The expected round count, represented by its survival sum. Using the
smallest wider power-of-two trial gives a bound of two, independent of A. -/
theorem expected_rounds_le_two (A : ℕ) (hA : 0 < A) :
    (∑' k : ℕ, (1-(A:ℝ)/(roundSize A:ℝ))^k) ≤ 2 := by
  have hAB := (roundSize_bounds hA).1
  have hB := hA.trans_le hAB
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hB' : 0 < (roundSize A : ℝ) := by exact_mod_cast hB
  have hAB' : (A : ℝ) ≤ (roundSize A : ℝ) := by exact_mod_cast hAB
  have hB2 : (roundSize A : ℝ) ≤ 2*(A:ℝ) := by
    exact_mod_cast (roundSize_bounds hA).2.le
  have h0 : 0 ≤ (1 - (A:ℝ)/(roundSize A:ℝ)) :=
    sub_nonneg.mpr ((div_le_iff₀ hB').mpr (by simpa using hAB'))
  have h1 : 1 - (A:ℝ)/(roundSize A:ℝ) < 1 := by
    have h := div_pos hA' hB'
    linarith
  rw [tsum_geometric_of_lt_one h0 h1]
  have hh : (1 : ℝ)-(1-(A:ℝ)/(roundSize A:ℝ)) = (A:ℝ)/(roundSize A:ℝ) := by ring
  rw [hh, inv_div]
  exact (div_le_iff₀ hA').mpr hB2

/-- No fixed finite number of fair bits can supply the exact 1/3 mass
required by the triangle example in §7. -/
theorem no_bounded_fair_bits_for_third (i k : ℕ) :
    (i:ℚ)/(2:ℚ)^k ≠ 1/3 := by
  intro heq
  have hp : (2:ℚ)^k ≠ 0 := by positivity
  have hrat : (3:ℚ)*(i:ℚ) = (2:ℚ)^k := by
    field_simp [hp] at heq
    linarith
  have hn : 3*i = 2^k := by exact_mod_cast hrat
  have hd : 3 ∣ 2^k := ⟨i, hn.symm⟩
  have hbad : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
  exact (by decide : ¬3 ∣ 2) hbad

#print axioms exact_rejection_mass
#print axioms rejection_survival_vanishes
#print axioms expected_rounds_le_two
#print axioms no_bounded_fair_bits_for_third
end LeanSuite.SamplingRejection
