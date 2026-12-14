import Suite.FranklV22YZLateActualBivariateRateCenter

namespace FranklV22YZLateOriginalPairGradientBox
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap)
open FranklV22YZLateActualBivariateRateCenter (F rateDx rateDy)
open FranklV22YZLateOuterPairBoxes (bend)

structure GradientBox where
  value : QInterval
  dx : QInterval
  dy : QInterval

def GP (AI AQ Base X Y AX AY AXX AYY AXY dAX dAY dAXX dAYY dAXY SX SY CX CY : QInterval) :
    GradientBox :=
  let W := rdiv (sub AQ AY) (sub AX AY)
  let W1 := sub (point 1) W
  let WX := rdiv (neg (rmul W dAX)) (sub AX AY)
  let WY := rdiv (neg (rmul W1 dAY)) (sub AX AY)
  let G := sub (sub (rmul (point 2) AXY) AXX) AYY
  let GX := rmul (point 2) (sub (rmul Y dAXY) (rmul X dAXX))
  let GY := rmul (point 2) (sub (rmul X dAXY) (rmul Y dAYY))
  let Bal := add (sub SX SY) (rmul (rmul AI (sub (point 1) (rmul (point 2) W))) G)
  let Aww := rmul (rmul AI W) W1
  ⟨add Base (add (add (rmul W SX) (rmul W1 SY)) (rmul Aww G)),
    add (add (rmul W CX) (rmul WX Bal)) (rmul Aww GX),
    add (add (rmul W1 CY) (rmul WY Bal)) (rmul Aww GY)⟩

theorem GP_exact_sound {AI AQ Base X Y AX AY AXX AYY AXY dAX dAY dAXX dAYY dAXY SX SY CX CY : QInterval}
    {a b base x y fx fy dx dy : ℝ}
    (HA : Holds AI a) (HB : Holds AQ b) (HBase : Holds Base base)
    (HX : Holds X x) (HY : Holds Y y)
    (AX0 : Holds AX (FranklV22YZEarlyTangent.A0 x)) (AY0 : Holds AY (FranklV22YZEarlyTangent.A0 y))
    (AXX0 : Holds AXX (FranklV22YZEarlyTangent.A0 (x*x)))
    (AYY0 : Holds AYY (FranklV22YZEarlyTangent.A0 (y*y)))
    (AXY0 : Holds AXY (FranklV22YZEarlyTangent.A0 (x*y)))
    (DX : Holds dAX (coordDerivative x)) (DY : Holds dAY (coordDerivative y))
    (DXX : Holds dAXX (coordDerivative (x*x))) (DYY : Holds dAYY (coordDerivative (y*y)))
    (DXY : Holds dAXY (coordDerivative (x*y)))
    (HSX : Holds SX fx) (HSY : Holds SY fy) (HCX : Holds CX dx) (HCY : Holds CY dy)
    (D : 0<(sub AX AY).lo) :
    let J := GP AI AQ Base X Y AX AY AXX AYY AXY dAX dAY dAXX dAYY dAXY SX SY CX CY
    let W := weight b x y
    let Bal := fx-fy+a*(1-2*W)*gap x y
    Holds J.value (base+bend fx fy (a*gap x y) W) ∧
    Holds J.dx (W*dx+(-W*coordDerivative x/(FranklV22YZEarlyTangent.A0 x-FranklV22YZEarlyTangent.A0 y))*Bal+
      a*W*(1-W)*(2*(y*coordDerivative (x*y)-x*coordDerivative (x*x)))) ∧
    Holds J.dy ((1-W)*dy+(-(1-W)*coordDerivative y/(FranklV22YZEarlyTangent.A0 x-FranklV22YZEarlyTangent.A0 y))*Bal+
      a*W*(1-W)*(2*(x*coordDerivative (x*y)-y*coordDerivative (y*y)))) := by
  have I1 : Holds (point 1) (1:ℝ) := by simpa only [Rat.cast_one] using point_ok 1
  have I2 : Holds (point 2) (2:ℝ) := by simpa only [Rat.cast_ofNat] using point_ok 2
  have Sep := sub_ok AX0 AY0
  have W := rdiv_ok (sub_ok HB AY0) Sep D
  have W1 := sub_ok I1 W
  have WX := rdiv_ok (neg_ok (rmul_ok W DX)) Sep D
  have WY := rdiv_ok (neg_ok (rmul_ok W1 DY)) Sep D
  have G := sub_ok (sub_ok (rmul_ok I2 AXY0) AXX0) AYY0
  have GX := rmul_ok I2 (sub_ok (rmul_ok HY DXY) (rmul_ok HX DXX))
  have GY := rmul_ok I2 (sub_ok (rmul_ok HX DXY) (rmul_ok HY DYY))
  have Bal := add_ok (sub_ok HSX HSY) (rmul_ok (rmul_ok HA (sub_ok I1 (rmul_ok I2 W))) G)
  have Aww := rmul_ok (rmul_ok HA W) W1
  refine ⟨?_,?_,?_⟩
  · unfold GP bend weight gap
    have L := add_ok HBase (add_ok (add_ok (rmul_ok W HSX) (rmul_ok W1 HSY)) (rmul_ok Aww G))
    convert L using 1
    ring
  · simpa only [GP,neg_mul,weight,gap] using
      add_ok (add_ok (rmul_ok W HCX) (rmul_ok WX Bal)) (rmul_ok Aww GX)
  · simpa only [GP,neg_mul,weight,gap] using
      add_ok (add_ok (rmul_ok W1 HCY) (rmul_ok WY Bal)) (rmul_ok Aww GY)

end FranklV22YZLateOriginalPairGradientBox
#print axioms FranklV22YZLateOriginalPairGradientBox.GP_exact_sound
