import Suite.FranklV22YZLateFittedEntropyCancellation
import Suite.FranklV22YZLateGuardedFirstAtomicSiteJet
import Suite.FranklV22YZLateOuterRowCoefficients
import Suite.FranklV22YZLateFastActualCompactCenterRows
import Suite.FranklV22YZLateActualFitWindowEndpoint

namespace FranklV22YZLateFittedDySign
open Real Set FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap)
open FranklV22YZLateActualBivariateRateCenter (rateDy)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZLateFastDirectedCoordinate
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateFittedEntropyCancellation

noncomputable def dyCore (a b : ℝ) (s : ℝ→ℝ) (x y d : ℝ) :=
  let v := coordDerivative y/(A0 x-A0 y)
  let g := gap x y
  let dg := 2*(x*coordDerivative (x*y)-y*coordDerivative (y*y))
  d-v*(s x-s y+a*g)+weight b x y*(a*dg+2*v*a*g)

theorem rateDy_eq_mul_core (a b : ℝ) (s : ℝ→ℝ) (x y d : ℝ) :
    rateDy a b s x y d=(1-weight b x y)*dyCore a b s x y d := by
  unfold rateDy dyCore
  ring

def coreBox (AI AQ X Y AX AY AXX AYY AXY DY DYY DXY SX SY SDY : QInterval) : QInterval :=
  let S := sub AX AY
  let V := rdiv DY S
  let W := rdiv (sub AQ AY) S
  let G := sub (sub (rmul (point 2) AXY) AXX) AYY
  let GY := rmul (point 2) (sub (rmul X DXY) (rmul Y DYY))
  add (sub SDY (rmul V (add (sub SX SY) (rmul AI G))))
    (rmul W (add (rmul AI GY) (rmul (rmul (rmul (point 2) V) AI) G)))

theorem coreBox_sound {AI AQ X Y AX AY AXX AYY AXY DY DYY DXY SX SY SDY : QInterval}
    {a b x y d : ℝ} {s : ℝ→ℝ}
    (HA : Holds AI a) (HB : Holds AQ b) (HX : Holds X x) (HY : Holds Y y)
    (AX0 : Holds AX (A0 x)) (AY0 : Holds AY (A0 y))
    (AXX0 : Holds AXX (A0 (x*x))) (AYY0 : Holds AYY (A0 (y*y))) (AXY0 : Holds AXY (A0 (x*y)))
    (Hdy : Holds DY (coordDerivative y)) (Hyy : Holds DYY (coordDerivative (y*y)))
    (Hxy : Holds DXY (coordDerivative (x*y)))
    (HSX : Holds SX (s x)) (HSY : Holds SY (s y)) (HSDY : Holds SDY d)
    (hs : 0<(sub AX AY).lo) :
    Holds (coreBox AI AQ X Y AX AY AXX AYY AXY DY DYY DXY SX SY SDY) (dyCore a b s x y d) := by
  have I2 : Holds (point 2) (2:ℝ) := by simpa only [Rat.cast_ofNat] using point_ok 2
  have Sep := sub_ok AX0 AY0
  have V := rdiv_ok Hdy Sep hs
  have W := rdiv_ok (sub_ok HB AY0) Sep hs
  have G := sub_ok (sub_ok (rmul_ok I2 AXY0) AXX0) AYY0
  have GY := rmul_ok I2 (sub_ok (rmul_ok HX Hxy) (rmul_ok HY Hyy))
  exact add_ok (sub_ok HSDY (rmul_ok V (add_ok (sub_ok HSX HSY) (rmul_ok HA G))))
    (rmul_ok W (add_ok (rmul_ok HA GY) (rmul_ok (rmul_ok (rmul_ok I2 V) HA) G)))

def γI : QInterval := point 0.2224
def site0 (r : Row) (B : RowI) (X : QInterval) : Option (QInterval×QInterval) :=
  FranklV22YZLateGuardedFirstAtomicSiteJet.actualSiteJet B.nA γI (point r.m) B.nK (point r.tau)
    B.nD (point 0) (point r.eta) X

def rowCore (r : Row) (B : RowI) (AQ X Y : QInterval) : Option QInterval := do
  let ax ← fastA0Box X
  let ay ← fastA0Box Y
  if 0<(sub ax ay).lo then
    let axx ← fastA0Box (sqI X)
    let ayy ← fastA0Box (sqI Y)
    let axy ← fastA0Box (rmul X Y)
    let dy ← fastCoordDerivBox Y
    let dyy ← fastCoordDerivBox (sqI Y)
    let dxy ← fastCoordDerivBox (rmul X Y)
    let sx ← site0 r B X
    let sy ← site0 r B Y
    return coreBox B.nA AQ X Y ax ay axx ayy axy dy dyy dxy sx.1 sy.1 sy.2
  else none

open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterNumerator (beta)
open FranklV22YZLateFastActualCompactCenterRows (score)
open FranklV22YZEarlyTangent (A0_derivative)

theorem rowCore_sound {r : Row} {B : RowI} {AQ X Y J : QInterval} {q x y : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (MR : rowIntervals r=some B)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioo (0:ℝ) 1) (Y0 : y∈Ioo (0:ℝ) 1)
    (E : rowCore r B AQ X Y=some J) :
    ∃ d,Holds J d ∧ HasDerivAt (score r q x) ((1-weight (A0 q) x y)*d) y := by
  unfold rowCore at E
  obtain ⟨AX,ha,E⟩ := Option.bind_eq_some.mp E
  obtain ⟨AY,hb,E⟩ := Option.bind_eq_some.mp E
  split at E
  · next S =>
    obtain ⟨AXX,hc,E⟩ := Option.bind_eq_some.mp E
    obtain ⟨AYY,hd,E⟩ := Option.bind_eq_some.mp E
    obtain ⟨AXY,he,E⟩ := Option.bind_eq_some.mp E
    obtain ⟨DY,hf,E⟩ := Option.bind_eq_some.mp E
    obtain ⟨DYY,hg,E⟩ := Option.bind_eq_some.mp E
    obtain ⟨DXY,hh,E⟩ := Option.bind_eq_some.mp E
    obtain ⟨SX,hx,E⟩ := Option.bind_eq_some.mp E
    obtain ⟨SY,hy,E⟩ := Option.bind_eq_some.mp E
    change some (coreBox B.nA AQ X Y AX AY AXX AYY AXY DY DYY DXY SX.1 SY.1 SY.2)=some J at E
    have EJ := Option.some.inj E
    subst J
    obtain ⟨alpha,_,kk,dd,_⟩ := rowIntervals_actual_sound r M MR
    have Gamma : Holds γI sourceΓ := by
      have C : sourceΓ=((0.2224:ℚ):ℝ) := by
        norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
      rw [C]; exact point_ok _
    have H0 : Holds (point 0) (0:ℝ) := by simpa only [Rat.cast_zero] using point_ok 0
    obtain ⟨Sx,_,_,_⟩ := FranklV22YZLateGuardedFirstAtomicSiteJet.actualSiteJet_sound
      alpha Gamma (point_ok r.m) kk (point_ok r.tau) dd H0 (point_ok r.eta) HX X0 hx
    obtain ⟨Sy,dy,Dsy,Ds⟩ := FranklV22YZLateGuardedFirstAtomicSiteJet.actualSiteJet_sound
      alpha Gamma (point_ok r.m) kk (point_ok r.tau) dd H0 (point_ok r.eta) HY Y0 hy
    have AX0 := fastA0Box_sound HX ha
    have AY0 := fastA0Box_sound HY hb
    have AXX0 := fastA0Box_sound (sqI_ok HX) hc
    have AYY0 := fastA0Box_sound (sqI_ok HY) hd
    have AXY0 := fastA0Box_sound (rmul_ok HX HY) he
    have DY0 := fastCoordDerivBox_sound HY hf
    have DYY0 := fastCoordDerivBox_sound (sqI_ok HY) hg
    have DXY0 := fastCoordDerivBox_sound (rmul_ok HX HY) hh
    have sep := sub_ne_zero.mp (posH (sub_ok AX0 AY0) S).ne'
    rw [pow_two x] at AXX0
    rw [pow_two y] at AYY0 DYY0
    have Encl := coreBox_sound alpha HQ HX HY AX0 AY0 AXX0 AYY0 AXY0 DY0 DYY0 DXY0 Sx Sy Dsy S
    have Cd := actual_fitted_price_derivative_y (a:=indepWeight (r.m:ℝ)) (b:=A0 q)
      (β:=beta/(r.m:ℝ)) (base:= sourceΓ*(trueK-(r.tau:ℝ)^2)-
        FranklV22YZLateOuterNumerator.offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2-(r.eta:ℝ))
      ⟨X0.1,X0.2.le⟩ Y0 sep Ds (A0_derivative y Y0)
    rw [rateDy_eq_mul_core] at Cd
    have hSite : (fun u=>atomicSite (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
          (r.tau:ℝ) trueDelta 0 (r.eta:ℝ) u-(beta/(r.m:ℝ))*A0 u) =
        atomicSite (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
          (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ) := by
      funext u
      unfold atomicSite
      simp only [zero_mul,sub_zero]
      ring
    rw [hSite] at Cd
    exact ⟨_,Encl,Cd⟩
  · contradiction

end FranklV22YZLateFittedDySign
#print axioms FranklV22YZLateFittedDySign.rowCore_sound
