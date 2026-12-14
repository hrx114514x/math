import Suite.FranklV22YZLateFittedEntropyCancellation
import Suite.FranklV22YZLateConstrainedPairJets
import Suite.FranklV22YZLateFittedDySign
import Suite.FranklV22YZLateOuterRowCoefficients
import Suite.FranklV22YZLateFastActualCompactCenterRows
import Suite.FranklV22YZLateActualFitWindowEndpoint

namespace FranklV22YZLateSmallHighFittedDy
open Real Set FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap)
open FranklV22YZLateActualBivariateRateCenter (rateDy)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZLateFastDirectedCoordinate
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)
open FranklV22YZLateFittedEntropyCancellation

def γI : QInterval := point 0.2224
open FranklV22YZLateFittedDySign (coreBox coreBox_sound rateDy_eq_mul_core)
open FranklV22YZLateConstrainedPairJets (smallValue smallValue_sound largeJet largeJet_sound)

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
    let sx ← smallValue B.nA γI (point r.m) B.nK (point r.tau) B.nD (point r.eta) X axx
    let sy ← largeJet B.nA γI (point r.m) B.nK (point r.tau) B.nD (point r.eta) Y ayy dyy
    return coreBox B.nA AQ X Y ax ay axx ayy axy dy dyy dxy sx sy.1 sy.2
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
    change some (coreBox B.nA AQ X Y AX AY AXX AYY AXY DY DYY DXY SX SY.1 SY.2)=some J at E
    have EJ := Option.some.inj E
    subst J
    obtain ⟨alpha,_,kk,dd,_⟩ := rowIntervals_actual_sound r M MR
    have Gamma : Holds γI sourceΓ := by
      have C : sourceΓ=((0.2224:ℚ):ℝ) := by
        norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS,Rat.cast_ofScientific]
      rw [C]; exact point_ok _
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
    have Sx := smallValue_sound alpha Gamma (point_ok r.m) kk (point_ok r.tau) dd (point_ok r.eta) HX AXX0 hx
    obtain ⟨Sy,dy,Dsy,Ds⟩ := largeJet_sound alpha Gamma (point_ok r.m) kk (point_ok r.tau)
      dd (point_ok r.eta) HY AYY0 DYY0 Y0 hy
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

end FranklV22YZLateSmallHighFittedDy
#print axioms FranklV22YZLateSmallHighFittedDy.rowCore_sound
