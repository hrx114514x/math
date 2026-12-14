import Suite.FranklV22YZLateFittedDyCover
import Suite.FranklV22YZLateAllowance136B58To60Dy

namespace FranklV22YZLateAllowance136B58To60DyLower8889
open Real Set FranklV22YZIntervals
open FranklV22YZLateFittedDyCover
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateFastActualCompactCenterRows (score)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateFittedEntropyCancellation (exact_weight_entropy_fit)
open FranklV22YZLateActualBivariateRateCenter (actual_two_rate_value_eq)

def X : QInterval := ⟨0.58,0.60⟩
def Y : QInterval := ⟨0.88,0.89⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem numeric : band profileB qBandB X Y 11=true := by native_decide

theorem actual_B_paid_58_to_60_lower_8889 {q x y w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds X x) (HY : Holds Y y)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have Q := HQ
  have V := HX
  norm_num [Holds,qBandB,X,Rat.cast_ofScientific] at Q V
  have X0 : x∈Ioo (0:ℝ) 1 := ⟨by linarith [V.1],by linarith [V.2]⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have xq : x<q := by linarith only [V.2,Q.1]
  have allY (t : ℝ) (ht : Holds Y t) : t∈Ioo (0:ℝ) 1 ∧ q≤t := by
    norm_num [Holds,Y,Rat.cast_ofScientific] at ht
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by linarith only [Q.2,ht.1]⟩
  let u : ℝ := (Y.hi:ℝ)
  have ue : u=0.89 := by norm_num [u,Y,Rat.cast_ofScientific]
  have U : u∈Ioc (0:ℝ) 1 := by rw [ue]; norm_num
  have qu : q≤u := by rw [ue]; linarith only [Q.2]
  have xu : x<u := xq.trans_le qu
  have X1 : x∈Ioc (0:ℝ) 1 := ⟨X0.1,X0.2.le⟩
  have S := actual_A0_strict_closed X1 U xu
  have sep := S.ne'
  let ω := weight (A0 q) x u
  have W : ω∈Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (actual_A0_strict_closed.antitoneOn Q0 U qu)) (sub_nonneg.mpr S.le)
    · exact (div_le_one (sub_pos.mpr S)).2
        (sub_le_sub_right (actual_A0_strict_closed.antitoneOn X1 Q0 xq.le) (A0 u))
  have Hfit : ω*A0 x+(1-ω)*A0 u=A0 q := exact_weight_entropy_fit sep
  have HX0 : Holds FranklV22YZLateAllowance136B58To60Dy.X x := HX
  have HU : Holds FranklV22YZLateAllowance136B58To60Dy.Y u := by rw [ue]; norm_num [Holds,FranklV22YZLateAllowance136B58To60Dy.Y,Rat.cast_ofScientific]
  have old := FranklV22YZLateAllowance136B58To60Dy.actual_B_paid_58_to_60_lower_top HQ HX0 HU Hfit
  have face : 0<score profileB q x (Y.hi:ℝ) := by
    unfold genuinePaidPair at old
    rw [actual_two_rate_value_eq sep Hfit] at old
    exact old
  exact from_upper_face 11 (by norm_num [profileB,Rat.cast_ofScientific]) HQ HX HY X0 Q0 xq allY FIT numeric face

end FranklV22YZLateAllowance136B58To60DyLower8889
#print axioms FranklV22YZLateAllowance136B58To60DyLower8889.actual_B_paid_58_to_60_lower_8889
