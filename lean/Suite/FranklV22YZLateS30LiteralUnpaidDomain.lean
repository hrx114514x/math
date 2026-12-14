import Suite.FranklV22YZLateAtomBox
import Suite.FranklV22ShiftRatEntropy

namespace FranklV22YZLateS30LiteralUnpaidDomain
open Real Set
open FranklV22YZEarlyRawTransfer (sourceS bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22ShiftRatEntropy (Hhi bounded_h valid)
open FranklV22ShiftLateScalar (h_eq_bin)

theorem exact_original_fit_870_mean_cap : (0.64:ℝ)*A0 (0.870:ℝ)<0.295 := by
  have Certified : valid (0.870:ℚ) ∧ ((0.64:ℚ)*Hhi (0.870:ℚ)/(0.870:ℚ):ℚ)<0.295 := by native_decide
  have V := (bounded_h (0.870:ℚ) Certified.1).2
  have Q := Certified.2
  have L : (((0.64:ℚ)*Hhi (0.870:ℚ)/(0.870:ℚ):ℚ):ℝ)<((0.295:ℚ):ℝ) :=
    Rat.cast_lt.mpr Q
  push_cast at L
  rw [Rat.cast_ofScientific] at V
  rw [A0,bitEntropy_eq_bin,←h_eq_bin]
  have P := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right V (by norm_num : (0:ℝ)≤0.870))
    (by norm_num : (0:ℝ)≤0.64)
  exact P.trans_lt (by simpa only [mul_div_assoc] using L)

/-- B.5's four literal original paid conditions. The exact two-rate
forecast shape of condition 2 is carried as a separate proposition
rather than treated as a consequence of the two scalar coordinates. -/
def originalPaid (m q : ℝ) (twoRateAtS : Prop) : Prop :=
  q≤0.629 ∨
  (m=sourceS ∧ 0.629≤q ∧ q≤0.732 ∧ twoRateAtS) ∨
  ((q≤0.850 ∧ 0.622≤m) ∨
    ((0.850≤q ∧ q≤0.856) ∧ 0.625≤m) ∨
    (0.850≤q ∧ q<0.91324 ∧ 0.64≤m)) ∨
  (((0.850≤q ∧ q≤0.85225) ∧ 0.622≤m) ∨
    ((0.856≤q ∧ q≤0.8595) ∧ 0.625≤m))

theorem actual_B9_unpaid_domain {m q : ℝ} {twoRateAtS : Prop}
    (M : sourceS≤m) (Q : q∈Set.Ioc (0:ℝ) 1) (Roof : q<0.91324)
    (E : (0.295:ℝ)<m*A0 q) (NotPaid : ¬originalPaid m q twoRateAtS) :
    (0.629:ℝ)<q ∧ q<0.870 ∧ sourceS≤m ∧ m<0.64 := by
  have Lo : (0.629:ℝ)<q := by
    by_contra! H
    exact NotPaid (Or.inl H)
  have Mhi : m<0.64 := by
    by_contra! H
    apply NotPaid
    right
    right
    left
    by_cases B : q≤0.850
    · exact Or.inl ⟨B,by linarith only [H]⟩
    · exact Or.inr (Or.inr ⟨(lt_of_not_ge B).le,Roof,H⟩)
  have Qhi : q<0.870 := by
    by_contra! H
    have P : A0 q≤A0 (0.870:ℝ) := A0_antitone_closed
      (by norm_num : (0.870:ℝ)∈Set.Ioc 0 1) Q H
    have Z : 0≤A0 q := by
      unfold A0
      rw [bitEntropy_eq_bin]
      exact div_nonneg (binEntropy_nonneg Q.1.le Q.2) Q.1.le
    have A := mul_le_mul_of_nonneg_right Mhi.le Z
    have B := mul_le_mul_of_nonneg_left P (by norm_num : (0:ℝ)≤0.64)
    exact (lt_irrefl (m*A0 q)) ((A.trans B).trans_lt (exact_original_fit_870_mean_cap.trans E))
  exact ⟨Lo,Qhi,M,Mhi⟩

/-- If the original paid cases have actually been proved nonnegative
for this record, its negative shifted score can only lie in the
displayed residual domain. It says nothing about signs within it. -/
theorem actual_B9_negative_region {m q e shiftedScore : ℝ} {twoRateAtS : Prop}
    (M : sourceS≤m) (Q : q∈Set.Ioc (0:ℝ) 1) (Roof : q<0.91324)
    (Fit : e=m*A0 q) (Entropy : (0.295:ℝ)<e)
    (PaidSign : originalPaid m q twoRateAtS → 0≤shiftedScore)
    (Negative : shiftedScore<0) :
    (0.629:ℝ)<q ∧ q<0.870 ∧ sourceS≤m ∧ m<0.64 := by
  apply actual_B9_unpaid_domain (twoRateAtS:=twoRateAtS) M Q Roof
  · simpa only [Fit] using Entropy
  · exact fun H=>not_lt_of_ge (PaidSign H) Negative

end FranklV22YZLateS30LiteralUnpaidDomain
#print axioms FranklV22YZLateS30LiteralUnpaidDomain.actual_B9_unpaid_domain

#print axioms FranklV22YZLateS30LiteralUnpaidDomain.actual_B9_negative_region
