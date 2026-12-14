import Suite.FKSSamplingCapacityTicketLift
import Suite.FKSSamplingCapacityTicketWidths
import Suite.FKSSamplingCapacityIntegerRational

namespace FKS
open LeanSuite.SamplingRejection
set_option maxHeartbeats 4500000

/-- The denominator product uses positive integers. Every suffix
product in the defining recursion is bounded by the final product. -/
theorem cap_grid_common_den_suffix_le (w : List ℚ) (i : ℕ) :
    commonDen (w.drop i)≤commonDen w := by
  induction w generalizing i with
  | nil => simp
  | cons q w ih =>
    cases i with
    | zero => exact le_rfl
    | succ i =>
      simp only [List.drop_succ_cons]
      exact (ih i).trans (by
        change commonDen w≤q.den*commonDen w
        have h := Nat.mul_le_mul_right (commonDen w) (show 1≤q.den from q.den_pos)
        simpa using h)

theorem cap_grid_rational_num_carry_width (D : ℕ) (q : ℚ) (hq : 0≤q ∧ q≤1)
    (hd : q.den∣D) (hD : 0<D) :
    let b := Nat.clog 2 D
    Nat.clog 2 q.den≤b ∧ Nat.clog 2 q.num.toNat≤b ∧
      Nat.clog 2 (D/q.den)≤b ∧ Nat.clog 2 (capGridRationalNumerator D q)≤b := by
  intro b
  have hA : q.den≤D := Nat.le_of_dvd hD hd
  have hQ : (0:ℚ)<q.den := by exact_mod_cast q.den_pos
  have H : (q.num:ℚ)/(q.den:ℚ)≤1 := by simpa only [Rat.num_div_den] using hq.2
  have H' := (div_le_iff₀ hQ).mp H
  rw [one_mul] at H'
  have hNum0 : 0≤q.num := Rat.num_nonneg.mpr hq.1
  have Hz := Int.toNat_of_nonneg hNum0
  have hZ : (q.num.toNat:ℚ)=(q.num:ℚ) := by exact_mod_cast Hz
  have hn : q.num.toNat≤q.den := by exact_mod_cast (hZ.trans_le H')
  have hOut : capGridRationalNumerator D q≤D := by
    have h : (capGridRationalNumerator D q:ℚ)≤D := by
      rw [cap_grid_rational_numerator_value D q hq.1 hd]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq.2 (show (0:ℚ)≤D by positivity)
    exact_mod_cast h
  exact ⟨Nat.clog_mono_right 2 hA,Nat.clog_mono_right 2 (hn.trans hA),
    Nat.clog_mono_right 2 (Nat.div_le_self _ _),Nat.clog_mono_right 2 hOut⟩

#print axioms cap_grid_common_den_suffix_le
#print axioms cap_grid_rational_num_carry_width
end FKS
