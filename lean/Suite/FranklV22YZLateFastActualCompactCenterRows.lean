import Suite.FranklV22YZLateOriginalPairGradientBox
import Suite.FranklV22YZLateFastActualTwoRootSiteJet
import Suite.FranklV22YZLateFastDirectedCoordinate
import Suite.FranklV22YZLateOuterRowCoefficients
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateFastActualCompactCenterRows
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualCenter (centered actual_two_axis_centered_range)
open FranklV22YZLateFastActualTwoRootSiteJet (actualSiteJet actualSiteJet_sound)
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

def gamma : QInterval := point 0.2224

def rowActualSite (r : Row) (B : RowI) (X : QInterval) : Option (QInterval×QInterval) :=
  actualSiteJet B.nA gamma (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X

def rowPairGP (r : Row) (B : RowI) (AQ X Y : QInterval) : Option GradientBox := do
  if 0<X.lo ∧ X.hi<1 ∧ 0<Y.lo ∧ Y.hi<1 then
    let ax ← fastA0Box X
    let ay ← fastA0Box Y
    if 0<(sub ax ay).lo then
      let XX := sqI X
      let YY := sqI Y
      let XY := rmul X Y
      let axx ← fastA0Box XX
      let ayy ← fastA0Box YY
      let axy ← fastA0Box XY
      let dx ← fastCoordDerivBox X
      let dy ← fastCoordDerivBox Y
      let dxx ← fastCoordDerivBox XX
      let dyy ← fastCoordDerivBox YY
      let dxy ← fastCoordDerivBox XY
      let sx ← rowActualSite r B X
      let sy ← rowActualSite r B Y
      return GP B.nA AQ B.nBase X Y ax ay axx ayy axy dx dy dxx dyy dxy sx.1 sy.1 sx.2 sy.2
    else none
  else none

def centerPoint (X : QInterval) : ℚ := (X.lo+X.hi)/2

def rowPairCenter (r : Row) (B : RowI) (AQ X Y : QInterval) : Option ℚ := do
  let C ← rowPairGP r B AQ (point (centerPoint X)) (point (centerPoint Y))
  let R ← rowPairGP r B AQ X Y
  return (centered C.value R.dx R.dy X Y (centerPoint X) (centerPoint Y)).lo

noncomputable def score (r : Row) (q : ℝ) : ℝ→ℝ→ℝ :=
  F (indepWeight (r.m:ℝ)) (A0 q)
    (sourceΓ*(trueK-(r.tau:ℝ)^2)-offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2-(r.eta:ℝ))
    (atomicSite (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK (r.tau:ℝ) trueDelta
      (beta/(r.m:ℝ)) (r.eta:ℝ))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1800000 in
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
    cases e : fastCoordDerivBox X <;> simp [e,Option.bind] at H
    rename_i DX
    cases f : fastCoordDerivBox Y <;> simp [f,Option.bind] at H
    rename_i DY
    cases i : fastCoordDerivBox (sqI X) <;> simp [i,Option.bind] at H
    rename_i DXX
    cases j : fastCoordDerivBox (sqI Y) <;> simp [j,Option.bind] at H
    rename_i DYY
    cases v : fastCoordDerivBox (rmul X Y) <;> simp [v,Option.bind] at H
    rename_i DXY
    cases sx : rowActualSite r B X <;> simp [sx,Option.bind] at H
    rename_i SX
    cases sy : rowActualSite r B Y <;> simp [sy,Option.bind] at H
    rename_i SY
    obtain rfl := H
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

end FranklV22YZLateFastActualCompactCenterRows
#print axioms FranklV22YZLateFastActualCompactCenterRows.rowPairCenter_sound
