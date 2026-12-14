import Suite.FranklV22YZLateFirstOuterActualCells
import Suite.FranklV22YZLateFirstOuterAllActualFromChecks
import Suite.FranklV22YZLateFirstOuterAllActual1D

namespace FranklV22YZLateFirstOuterFourRateNative
open Real Set Finset
open scoped BigOperators
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterNumerator (physicalOffset)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLateAtomBox (A0Box A0Box_sound)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateFirstOuterActualCells
open FranklV22YZLateFirstOuterAllActualFromChecks
open FranklV22YZLateFirstOuterAllActual1D

theorem actual_clock_closed_coefficient_intervals :
    Holds αI trueIndependent ∧ Holds βI trueEntropyPrice ∧ Holds kI trueK ∧
      Holds δI trueDelta ∧ Holds baseI trueBase := by
  have C := literal_clock_config_native
  unfold firstConfigCheck at C
  simp only [Bool.and_eq_true,and_assoc] at C
  obtain ⟨A,B,K,D,P⟩ := C
  exact actual_first_config_from_closed_directed_results A B K D P

theorem actual_q_roof_coordinate_from_checked_jet : (1.05:ℝ)≤A0 0.62675 := by
  have H := qRoofCoordinate_numeric
  unfold qRoofCoordinateCheck at H
  cases T : A0Box (point 0.62675) with
  | none => simp [T] at H
  | some B =>
    rw [T] at H
    have Hq : (1.05:ℚ)≤B.lo := of_decide_eq_true H
    have Hr : ((1.05:ℚ):ℝ)≤(B.lo:ℝ) := Rat.cast_le.mpr Hq
    simpa only [Rat.cast_ofScientific] using
      Hr.trans (A0Box_sound (point_ok 0.62675) T).1

theorem actual_first_four_rate_tiles {I : Type*} [Fintype I]
    (p x : I→ℝ) (q : ℝ) (q0 : 0.622≤q) (q1 : q≤0.641)
    (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (E : ∑ i,p i*A0 (x i)=A0 q) (recip : (compareM:ℝ)*(∑ i,p i*(x i)⁻¹)≤1) :
    (0.001:ℝ)<
      trueIndependent*(∑ i,∑ j,p i*p j*A0 (x i*x j))+
      sourceΓ*(trueK-(compareTau:ℝ)^2+
        ∑ i,p i*twoBranch (x i/(compareM:ℝ)) (A0 (x i*x i)-trueK) (compareTau:ℝ) 0.09 trueDelta (compareM:ℝ))-
      trueEntropyPrice*A0 q-physicalOffset 0.001 (compareM:ℝ)/(compareM:ℝ)^2 := by
  obtain ⟨A,B,K,D,V⟩ := actual_clock_closed_coefficient_intervals
  exact original_low_outer_prefix_from_checked_site p x q A B K D V
    exact_full_rate_affine_compact_check actual_q_roof_coordinate_from_checked_jet q0 q1 P S X E recip

end FranklV22YZLateFirstOuterFourRateNative
#print axioms FranklV22YZLateFirstOuterFourRateNative.actual_first_four_rate_tiles
