import Suite.FranklV22YZLateFastActualCompactCenterRows
import Suite.FranklV22YZLateFastAtomWitnessUpper

namespace FranklV22YZLateOneAxisYGradient
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastDirectedCoordinate
open FranklV22YZLateFastActualCompactCenterRows (gamma rowActualSite score)
open FranklV22YZLateFastActualTwoRootSiteJet (actualSiteJet_sound)
open FranklV22YZLateFastAtomWitnessUpper (atomSiteUpper atomSiteUpper_sound)
open FranklV22YZLateFastRawAtom (atomSiteLower atomSiteLower_sound)
open FranklV22YZLateOriginalPairGradientBox (GP)
open FranklV22YZLateActualPairDerivative (weight gap coordDerivative)
open FranklV22YZLateActualBivariateRateCenter (exact_rate_dy)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)

def siteValue (r : Row) (B : RowI) (X : QInterval) : Option QInterval :=
  match rowActualSite r B X with
  | some J => some J.1
  | none => do
    let l ← atomSiteLower B.nA gamma (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X
    let u ← atomSiteUpper B.nA gamma (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X
    return ⟨l,u⟩

private theorem gamma_sound : Holds gamma sourceΓ := by
  have E : sourceΓ=((0.2224:ℚ):ℝ) := by
    norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
  rw [E]
  exact point_ok _

private theorem gamma_nonneg : 0≤sourceΓ := by
  norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]

theorem siteValue_sound {r : Row} {B : RowI} {X V : QInterval} {x : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (MR : rowIntervals r=some B)
    (HX : Holds X x) (X0 : x∈Ioo (0:ℝ) 1) (H : siteValue r B X=some V) :
    Holds V (atomicSite (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK (r.tau:ℝ)
      trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) x) := by
  obtain ⟨alpha,bb,kk,dd,_⟩ := rowIntervals_actual_sound r M MR
  unfold siteValue at H
  split at H
  · next J E =>
    obtain rfl := Option.some.inj H
    exact (actualSiteJet_sound alpha gamma_sound (point_ok r.m) kk (point_ok r.tau)
      dd bb (point_ok r.eta) HX X0 E).1
  · cases EL : atomSiteLower B.nA gamma (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X with
    | none => simp [EL] at H
    | some l =>
      cases EU : atomSiteUpper B.nA gamma (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X with
      | none => simp [EL,EU] at H
      | some u =>
        have I : (⟨l,u⟩ : QInterval)=V := by simpa [EL,EU,Option.bind] using H
        rw [←I]
        exact ⟨atomSiteLower_sound alpha gamma_sound (point_ok r.m) kk (point_ok r.tau) dd bb
          (point_ok r.eta) HX gamma_nonneg EL,
          atomSiteUpper_sound alpha gamma_sound (point_ok r.m) kk (point_ok r.tau) dd bb
          (point_ok r.eta) HX gamma_nonneg EU⟩

def rowDy (r : Row) (B : RowI) (AQ X Y : QInterval) : Option (QInterval×QInterval) := do
  if 0<X.lo ∧ X.hi<1 ∧ 0<Y.lo ∧ Y.hi<1 then
    let AX ← fastA0Box X
    let AY ← fastA0Box Y
    if 0<(sub AX AY).lo then
      let AXX ← fastA0Box (sqI X)
      let AYY ← fastA0Box (sqI Y)
      let AXY ← fastA0Box (rmul X Y)
      let DY ← fastCoordDerivBox Y
      let DYY ← fastCoordDerivBox (sqI Y)
      let DXY ← fastCoordDerivBox (rmul X Y)
      let SX ← siteValue r B X
      let SY ← rowActualSite r B Y
      let J := GP B.nA AQ B.nBase X Y AX AY AXX AYY AXY (point 0) DY (point 0) DYY DXY SX SY.1
        (point 0) SY.2
      return (J.value,J.dy)
    else none
  else none

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2200000 in
theorem rowDy_sound {r : Row} {B : RowI} {AQ X Y : QInterval} {D : QInterval×QInterval}
    {q x y : ℝ} (M : (r.m:ℝ)∈Ioo 0 1) (MR : rowIntervals r=some B)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y) (H : rowDy r B AQ X Y=some D) :
    Holds D.1 (score r q x y) ∧ (∃ d,Holds D.2 d ∧ HasDerivAt (score r q x) d y) := by
  unfold rowDy at H
  split at H
  · next L =>
    have X0 : x∈Ioo (0:ℝ) 1 :=
      ⟨(Rat.cast_pos.mpr L.1).trans_le HX.1,HX.2.trans_lt (by exact_mod_cast L.2.1)⟩
    have Y0 : y∈Ioo (0:ℝ) 1 :=
      ⟨(Rat.cast_pos.mpr L.2.2.1).trans_le HY.1,HY.2.trans_lt (by exact_mod_cast L.2.2.2)⟩
    cases a : fastA0Box X <;> simp [a,Option.bind] at H
    rename_i AX
    cases b : fastA0Box Y <;> simp [b,Option.bind] at H
    rename_i AY
    have DL : 0<(sub AX AY).lo := H.1
    have H := H.2
    cases c : fastA0Box (sqI X) <;> simp [c,Option.bind] at H
    rename_i AXX
    cases d : fastA0Box (sqI Y) <;> simp [d,Option.bind] at H
    rename_i AYY
    cases g : fastA0Box (rmul X Y) <;> simp [g,Option.bind] at H
    rename_i AXY
    cases f : fastCoordDerivBox Y <;> simp [f,Option.bind] at H
    rename_i DY
    cases j : fastCoordDerivBox (sqI Y) <;> simp [j,Option.bind] at H
    rename_i DYY
    cases v : fastCoordDerivBox (rmul X Y) <;> simp [v,Option.bind] at H
    rename_i DXY
    cases sx : siteValue r B X <;> simp [sx,Option.bind] at H
    rename_i SX
    cases sy : rowActualSite r B Y <;> simp [sy,Option.bind] at H
    rename_i SY
    obtain rfl := H
    obtain ⟨alpha,bb,kk,dd,base⟩ := rowIntervals_actual_sound r M MR
    have Sx := siteValue_sound M MR HX X0 sx
    obtain ⟨Sy,cy,Hcy,Dcy⟩ := actualSiteJet_sound alpha gamma_sound (point_ok r.m) kk (point_ok r.tau)
      dd bb (point_ok r.eta) HY Y0 sy
    have XA := fastA0Box_sound HX a
    have YA := fastA0Box_sound HY b
    have XXA := fastA0Box_sound (sqI_ok HX) c
    have YYA := fastA0Box_sound (sqI_ok HY) d
    have XYA := fastA0Box_sound (rmul_ok HX HY) g
    have Hy := fastCoordDerivBox_sound HY f
    have Hyy := fastCoordDerivBox_sound (sqI_ok HY) j
    have Hxy := fastCoordDerivBox_sound (rmul_ok HX HY) v
    have Ds : A0 x≠A0 y := sub_ne_zero.mp (posH (sub_ok XA YA) DL).ne'
    rw [pow_two x] at XXA
    rw [pow_two y] at YYA Hyy
    have I1 : Holds (point 1) (1:ℝ) := by simpa only [Rat.cast_one] using point_ok 1
    have I2 : Holds (point 2) (2:ℝ) := by simpa only [Rat.cast_ofNat] using point_ok 2
    have Sep := sub_ok XA YA
    have W := rdiv_ok (sub_ok HQ YA) Sep DL
    have W1 := sub_ok I1 W
    have WY := rdiv_ok (neg_ok (rmul_ok W1 Hy)) Sep DL
    have G := sub_ok (sub_ok (rmul_ok I2 XYA) XXA) YYA
    have GY := rmul_ok I2 (sub_ok (rmul_ok HX Hxy) (rmul_ok HY Hyy))
    have Bal := add_ok (sub_ok Sx Sy) (rmul_ok (rmul_ok alpha (sub_ok I1 (rmul_ok I2 W))) G)
    have Aww := rmul_ok (rmul_ok alpha W) W1
    refine ⟨?_,⟨_,?_,exact_rate_dy ⟨X0.1,X0.2.le⟩ Y0 Ds Dcy⟩⟩
    · unfold GP score FranklV22YZLateActualBivariateRateCenter.F
        FranklV22YZLateOuterPairBoxes.bend weight gap
      have V := add_ok base (add_ok (add_ok (rmul_ok W Sx) (rmul_ok W1 Sy)) (rmul_ok Aww G))
      convert V using 1
      ring
    · simpa only [GP,FranklV22YZLateActualBivariateRateCenter.rateDy,neg_mul,weight,gap] using
        add_ok (add_ok (rmul_ok W1 Hcy) (rmul_ok WY Bal)) (rmul_ok Aww GY)
  · contradiction

end FranklV22YZLateOneAxisYGradient
#print axioms FranklV22YZLateOneAxisYGradient.rowDy_sound

