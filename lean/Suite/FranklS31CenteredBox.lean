import Suite.FranklS31TightRowOne
import Suite.FranklS31IntervalFast
import Suite.FranklS31ActualNorm

namespace FranklS31CenteredBox
open FranklS31Directed
open FranklS31TightRowOne
  (E C sq a0 V P m z energy M k hdelta shiftD tau eta feat stress site commonLow commonHigh)
open FranklS31ActualNorm (fit)

def dAE (v : E) : E := (1-v).ln/sq v
def dVE (v : E) : E := ((1-v).ln+v)/sq v
def dpPoly (v : E) : E :=
  C (fit 2)+v*(C (2*fit 3)+v*(C (3*fit 4)+v*(C (4*fit 5)+v*(C (5*fit 6)+v*
    (C (6*fit 7)+v*(C (7*fit 8)+v*(C (8*fit 9)+v*C (9*fit 10))))))))
def dPE (v : E) : E := -(M+C 0.87125)*dVE v-dpPoly v
def dFeatureE (v : E) : E := C 0.91*dAE (C 0.91*v)-dAE v
def dSiteE (free : Bool) (v : E) : E :=
  let d := a0 (sq v)-k
  let ds := 2*v*dAE (sq v)
  let cp := if free then tau*ds/Expr.sqrt d else (d+v*ds)/m-m*sq tau/sq v
  (-2*M*dVE v-2*v*dPE (sq v)+energy*cp-eta*m/sq v)

def partialE (forX : Bool) (q x y : E) : E :=
  let denom := a0 x-a0 y
  let w := (a0 q-a0 y)/denom
  let wx := -w*dAE x/denom
  let wy := -(1-w)*dAE y/denom
  let sx := site x (commonLow x)
  let sy := site y (commonHigh y)
  let gx := feat x
  let gy := feat y
  let g := P (sq x)+P (sq y)-2*P (x*y)
  let f := gy+w*(gx-gy)
  let balance := sx-sy+(1-2*w)*g
  let dprice := 2*(f-C 0.1035)/C 0.015095317+C 0.0099923
  let dgx := 2*(x*dPE (sq x)-y*dPE (x*y))
  let dgy := 2*(y*dPE (sq y)-x*dPE (x*y))
  if forX then
    z*(w*dSiteE true x+wx*balance+w*(1-w)*dgx+
      dprice*(w*dFeatureE x+wx*(gx-gy)))
  else
    z*((1-w)*dSiteE false y+wy*balance+w*(1-w)*dgy+
      dprice*((1-w)*dFeatureE y+wy*(gx-gy)))

def x₀ : ℚ := 0.7645
def y₀ : ℚ := 0.9355
def radius : ℚ := 0.00018
def region : Nat→Box
  | 0 => Box.point 0.8556
  | 1 => ⟨x₀-radius,x₀+radius⟩
  | 2 => ⟨y₀-radius,y₀+radius⟩
  | _ => Box.point 0
def center : Nat→Box
  | 0 => Box.point 0.8556
  | 1 => Box.point x₀
  | 2 => Box.point y₀
  | _ => Box.point 0
def DX : E := partialE true (.coord 0) (.coord 1) (.coord 2)
def DY : E := partialE false (.coord 0) (.coord 1) (.coord 2)
def hingeSafe : E := hdelta-shiftD*Expr.sqrt (a0 (sq (.coord 1))-k)
def rootPositive : E := a0 (sq (.coord 1))-k
def lowBranch : E := FranklS31TightRowOne.branchX
def highBranch : E := FranklS31TightRowOne.branchY

def centered_check : Bool :=
  let mid := stress.intervalFast center
  let dx := DX.intervalFast region
  let dy := DY.intervalFast region
  let gh := hingeSafe.intervalFast region
  let rp := rootPositive.intervalFast region
  let lo := lowBranch.intervalFast region
  let hi := highBranch.intervalFast region
  mid.1 && dx.1 && dy.1 && gh.1 && rp.1 && lo.1 && hi.1 &&
  decide (0<gh.2.lo ∧ 0<rp.2.lo ∧ 0<lo.2.lo ∧ 0<hi.2.lo ∧
    (0.0065:ℚ)≤mid.2.lo-
      radius*max |dx.2.lo| |dx.2.hi|-
      radius*max |dy.2.lo| |dy.2.hi|)

theorem centered_box_checked : centered_check=true := by native_decide

end FranklS31CenteredBox
#print axioms FranklS31CenteredBox.centered_box_checked
