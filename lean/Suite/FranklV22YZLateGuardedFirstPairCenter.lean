import Suite.FranklV22YZLateGuardedFirstPairData

namespace FranklV22YZLateGuardedFirstPairCenter
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualCenter (centered actual_two_axis_centered_range)
open FranklV22YZLateGuardedFirstAtomicSiteJet (actualSiteJet actualSiteJet_sound)
open FranklV22YZLateFastDirectedCoordinate
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateOriginalPairGradientBox (GradientBox GP GP_exact_sound)
open FranklV22YZEarlyDirectedFull (left right)
open FranklV22YZLateActualBivariateRateCenter (F exact_rate_dx exact_rate_dy)
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
theorem rowPairGP_sound {r : Row} {B : RowI} {AQ X Y : QInterval} {J : GradientBox}
    {q x y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (MR : rowIntervals r=some B)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y) (H : rowPairGP r B AQ X Y=some J) :
    Holds J.value (score r q x y) ∧
    (∃ d,Holds J.dx d ∧ HasDerivAt (fun t=>score r q t y) d x) ∧
    (∃ d,Holds J.dy d ∧ HasDerivAt (score r q x) d y) := by
  unfold rowPairGP at H
  split at H
  · next L =>
    have X0 : x∈Ioo (0:ℝ) 1 :=
      ⟨(Rat.cast_pos.mpr L.1).trans_le HX.1,HX.2.trans_lt (by exact_mod_cast L.2.1)⟩
    have Y0 : y∈Ioo (0:ℝ) 1 :=
      ⟨(Rat.cast_pos.mpr L.2.2.1).trans_le HY.1,HY.2.trans_lt (by exact_mod_cast L.2.2.2)⟩
    obtain ⟨AX,a,H⟩ := Option.bind_eq_some.mp H
    obtain ⟨AY,b,H⟩ := Option.bind_eq_some.mp H
    split at H
    · next DL =>
      obtain ⟨AXX,c,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨AYY,d,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨AXY,g,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨DX,e,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨DY,f,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨DXX,i,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨DYY,j,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨DXY,v,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨SX,sx,H⟩ := Option.bind_eq_some.mp H
      obtain ⟨SY,sy,H⟩ := Option.bind_eq_some.mp H
      change some (GP B.nA AQ B.nBase X Y AX AY AXX AYY AXY DX DY DXX DYY DXY
        SX.1 SY.1 SX.2 SY.2) = some J at H
      have hJ := Option.some.inj H
      subst J
      obtain ⟨alpha,bb,kk,dd,base⟩ := rowIntervals_actual_sound r M MR
      have Gamma : Holds gamma sourceΓ := by
        have C : sourceΓ=((0.2224:ℚ):ℝ) := by
          norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
        rw [C]
        exact point_ok _
      obtain ⟨Sx,cx,Hcx,Dcx⟩ := actualSiteJet_sound alpha Gamma (point_ok r.m) kk (point_ok r.tau)
        dd bb (point_ok r.eta) HX X0 sx
      obtain ⟨Sy,cy,Hcy,Dcy⟩ := actualSiteJet_sound alpha Gamma (point_ok r.m) kk (point_ok r.tau)
        dd bb (point_ok r.eta) HY Y0 sy
      have XA := fastA0Box_sound HX a
      have YA := fastA0Box_sound HY b
      have XXA := fastA0Box_sound (sqI_ok HX) c
      have YYA := fastA0Box_sound (sqI_ok HY) d
      have XYA := fastA0Box_sound (rmul_ok HX HY) g
      have Hx := fastCoordDerivBox_sound HX e
      have Hy := fastCoordDerivBox_sound HY f
      have Hxx := fastCoordDerivBox_sound (sqI_ok HX) i
      have Hyy := fastCoordDerivBox_sound (sqI_ok HY) j
      have Hxy := fastCoordDerivBox_sound (rmul_ok HX HY) v
      have Ds : A0 x≠A0 y := sub_ne_zero.mp (posH (sub_ok XA YA) DL).ne'
      rw [pow_two x] at XXA Hxx
      rw [pow_two y] at YYA Hyy
      obtain ⟨V,P,Q⟩ := GP_exact_sound alpha HQ base HX HY XA YA XXA YYA XYA Hx Hy Hxx Hyy Hxy
        Sx Sy Hcx Hcy DL
      exact ⟨V,⟨_,P,exact_rate_dx X0 ⟨Y0.1,Y0.2.le⟩ Ds Dcx⟩,⟨_,Q,exact_rate_dy ⟨X0.1,X0.2.le⟩ Y0 Ds Dcy⟩⟩
    · contradiction
  · contradiction

theorem centerPoint_holds {X : QInterval} {x : ℝ} (H : Holds X x) :
    Holds X (centerPoint X:ℝ) := by
  unfold Holds centerPoint
  push_cast
  constructor <;> linarith only [H.1,H.2]

theorem rowPairCenter_sound {r : Row} {B : RowI} {AQ X Y : QInterval} {t : ℚ} {q x y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (MR : rowIntervals r=some B)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : rowPairCenter r B AQ X Y=some t) :
    (t:ℝ)≤score r q x y := by
  unfold rowPairCenter at H
  let cx := centerPoint X
  let cy := centerPoint Y
  cases S : rowPairGP r B AQ (point cx) (point cy) with
  | none => simp [cx,cy,S,Option.bind] at H
  | some C =>
    cases T : rowPairGP r B AQ X Y with
    | none=>simp [cx,cy,S,T,Option.bind] at H
    | some B0 =>
      have E : (centered C.value B0.dx B0.dy X Y cx cy).lo=t := by simpa [cx,cy,S,T] using H
      rw [←E]
      have FC := (rowPairGP_sound M MR HQ (point_ok cx) (point_ok cy) S).1
      have K := actual_two_axis_centered_range (score r q) HX HY
        (centerPoint_holds HX) (centerPoint_holds HY) FC
        (fun u v U V=>(rowPairGP_sound M MR HQ U V T).2.1)
        (fun u v U V=>(rowPairGP_sound M MR HQ U V T).2.2)
      exact K.1

end FranklV22YZLateGuardedFirstPairCenter
#print axioms FranklV22YZLateGuardedFirstPairCenter.rowPairCenter_sound
