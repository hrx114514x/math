import Suite.FranklV22YZLateOuterNumeratorLow
import Suite.FranklV22YZLateOuterNumeratorRemainder

namespace FranklV22YZLateOuterNumerator
open Set Real
open FranklV22YZIntervals
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterNumeratorLow FranklV22YZLateOuterNumeratorRemainder
set_option maxHeartbeats 2500000

/-- Preserve the actual offset derivative used by the original interval
checker, so the second allowance follows analytically without replay. -/
theorem checkNumerator_keeps_actual_paid_offset_jet
    {a margin : ℚ} {M : QInterval} {m q : ℝ}
    (H : checkNumerator a margin M=true) (HM : Holds M m) (mp : 0<m)
    (Q : q∈Ioo (0:ℝ) 1) (qr : q≤(roof:ℝ)) :
    ∃ d, HasDerivAt (offset a) d m ∧
      (margin:ℝ)<beta*m*A0 q+2*offset a m-m*d := by
  unfold checkNumerator at H
  cases E : numeratorBox a M with
  | none => simp [E] at H
  | some B =>
    rcases B with ⟨B,N⟩
    rw [E] at H
    obtain ⟨PB,PN⟩ := of_decide_eq_true H
    obtain ⟨hB,d,hD,hN⟩ := numeratorBox_sound HM E
    have bp : 0≤beta := (Rat.cast_nonneg.mpr PB).trans hB.1
    have qroof : (roof:ℝ)∈Ioo (0:ℝ) 1 := by norm_num [roof,Rat.cast_ofScientific]
    have Y := A0_antitone_actual Q qroof qr
    have K := mul_le_mul_of_nonneg_left Y (mul_nonneg bp mp.le)
    have PN' := (Rat.cast_lt.mpr PN).trans_le hN.1
    exact ⟨d,hD,by linarith only [PN',K]⟩

theorem coverNumerator_keeps_actual_paid_offset_jet
    {a margin : ℚ} {M : QInterval} {m q : ℝ} (n : ℕ)
    (H : coverNumerator a margin n M=true) (HM : Holds M m) (mp : 0<m)
    (Q : q∈Ioo (0:ℝ) 1) (qr : q≤(roof:ℝ)) :
    ∃ d, HasDerivAt (offset a) d m ∧
      (margin:ℝ)<beta*m*A0 q+2*offset a m-m*d := by
  induction n generalizing M with
  | zero => exact checkNumerator_keeps_actual_paid_offset_jet H HM mp Q qr
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with h | h
    · exact checkNumerator_keeps_actual_paid_offset_jet h HM mp Q qr
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      rcases box_cases HM with h | h
      · exact ih hl h
      · exact ih hr h

/-- Both true original allowances on the whole closed mean interval,
without rerunning a Boolean interval check, including the seam. -/
theorem both_original_allowances_paid_on_entire_mean_interval {m q : ℝ}
    (hm₀ : 0.6112≤m) (hm₁ : m≤0.91324)
    (hq : q∈Ioo (0:ℝ) 1) (hr : q≤(roof:ℝ)) :
    (∃ d,HasDerivAt (normalizedTail (0.001:ℚ) q) (d/m^3) m∧(0.29524:ℝ)<d) ∧
    (∃ d,HasDerivAt (normalizedTail (0.00136:ℚ) q) (d/m^3) m∧(0.29516:ℝ)<d) := by
  have mp : 0<m := by linarith
  have mi : m∈Ioo (0:ℝ) 1 := ⟨mp,by linarith⟩
  have h : ∃ d,HasDerivAt (offset (0.001:ℚ)) d m ∧
      (0.29524:ℝ)<beta*m*A0 q+2*offset (0.001:ℚ) m-m*d := by
    by_cases x : m≤0.62063875
    · have M : Holds firstEightMeans m := by
        simpa only [firstEightMeans,Holds,Rat.cast_ofScientific] using And.intro hm₀ x
      obtain ⟨d,hd,hh⟩ := coverNumerator_keeps_actual_paid_offset_jet 7
        firstEight_original_derivative_check M mp hq hr
      exact ⟨d,hd,by simpa only [Rat.cast_ofScientific] using hh⟩
    · have M : Holds remainingMeans m := by
        simpa only [remainingMeans,Holds,Rat.cast_ofScientific] using And.intro (le_of_not_ge x) hm₁
      obtain ⟨d,hd,hh⟩ := coverNumerator_keeps_actual_paid_offset_jet 10
        remaining_original_derivative_check M mp hq hr
      exact ⟨d,hd,by simpa only [Rat.cast_ofScientific] using hh⟩
  obtain ⟨d,hd,hm⟩ := h
  obtain ⟨hd',hm'⟩ := original_allowance_shift_136 mi hd hm
  exact ⟨⟨_,normalized_tail_derivative _ _ mp hd,hm⟩,⟨_,hd',hm'⟩⟩

end FranklV22YZLateOuterNumerator

#print axioms FranklV22YZLateOuterNumerator.both_original_allowances_paid_on_entire_mean_interval

