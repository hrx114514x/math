import Mathlib.Tactic

namespace FranklCapacityDuplicates

/-- Score multiplier for copies of one geometric threshold on identical axes. -/
noncomputable def copies (p : ℝ) (l : ℕ) : ℝ :=
  l * p^(l-1)

/-- The finite-search bound of chains/capacity.md: dropping a duplicate
length-m axis from l+1 copies when l≥m−1 cannot reduce its grouped score. -/
theorem duplicate_drop {m k l : ℕ} (hm : 2 ≤ m) (hk : k < m) (hl : m-1 ≤ l) :
    copies ((k:ℝ)/m) (l+1) ≤ copies ((k:ℝ)/m) l := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp : 0 ≤ (k:ℝ)/m := by positivity
  have hℓ : 1 ≤ l := by omega
  have hkm : (k:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hk
  have hkl : (k:ℝ) ≤ (l:ℝ) := by exact_mod_cast (show k ≤ l by omega)
  have hlf : 0 ≤ (l:ℝ) := by positivity
  have haux : (l+1:ℝ)*((k:ℝ)/m) ≤ l := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hm').mpr
    have h := mul_le_mul_of_nonneg_left hkm hlf
    nlinarith
  unfold copies
  rw [Nat.cast_add, Nat.cast_one, show l+1-1=l-1+1 by omega, pow_succ]
  calc
    ((l:ℝ)+1)*(((k:ℝ)/m)^(l-1)*((k:ℝ)/m))
      = (((l:ℝ)+1)*((k:ℝ)/m))*((k:ℝ)/m)^(l-1) := by ring
    _ ≤ (l:ℝ)*((k:ℝ)/m)^(l-1) := mul_le_mul_of_nonneg_right haux (pow_nonneg hp _)

/-- Exact universal cap used for the three-state-axis contribution in
both capacity examples.  The maximum is realized at l=2 and l=3. -/
theorem copies_two_thirds (l : ℕ) : copies (2/3) l ≤ 4/3 := by
  rcases lt_or_ge l 2 with h | h
  · interval_cases l <;> norm_num [copies]
  · induction l, h using Nat.le_induction with
    | base => norm_num [copies]
    | succ n hn ih =>
        exact (duplicate_drop (m:=3) (k:=2) (l:=n) (by norm_num) (by norm_num) (by omega)).trans ih

end FranklCapacityDuplicates

#print axioms FranklCapacityDuplicates.duplicate_drop
#print axioms FranklCapacityDuplicates.copies_two_thirds
