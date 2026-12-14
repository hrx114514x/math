import Suite.FranklS31TightRowOne

namespace FranklS31TightRowFour
open FranklS31Directed
open FranklS31TightRowOne
  (E C sq ent a0 V hp m z th r mu energy M k0 hdelta charge feat P constantAtSourceMean entropyPrice)

def tau : E := C 0.6865612
def eta : E := C 0.0938726
def slope : E := C 0.2227384
def k : E := k0-slope
def shiftD : E := 2*charge/(m*tau+(.sqrt (sq (m*tau)-charge)))
def price (u : E) : E :=
  let d := u-C 0.1355
  sq d/C 0.015095317+C (-0.0000043)*d
def fixed (q : E) : E :=
    (constantAtSourceMean+C (-0.27940238638))/z+(2*M-entropyPrice/m)*a0 q+
    M+C 0.87125+C 0.78112610634+energy*(k-sq tau)-eta-
    Expr.join (price (C 0.131)) (price (C 0.140))
def commonLow (x : E) : E :=
  let u := 2*Expr.sqrt ((a0 (sq x)-k)/4)
  2*tau*u+(Expr.meet 0 (hdelta-shiftD*u))/m
def commonHigh (y : E) : E := y*(a0 (sq y)-k)/m+m*sq tau/y
def site (x com : E) : E := -2*M*V x-P (sq x)+energy*com+eta*m/x
def numerator (q x y : E) : E :=
  let w := (a0 q-a0 y)/(a0 x-a0 y)
  z*(fixed q+w*site x (commonLow x)+(1-w)*site y (commonHigh y)+
    w*(1-w)*(P (sq x)+P (sq y)-2*P (x*y))+price (w*feat x+(1-w)*feat y))
def stress : E := numerator (.coord 0) (.coord 1) (.coord 2)

def cover : Nat→Box
  | 0 => ⟨0.855599999,0.8556⟩
  | 1 => ⟨0.062743999,0.062744001⟩
  | 2 => ⟨0.969675999,0.969676001⟩
  | _ => Box.point 0

-- The lower rate uses the source's free lower bound; the upper rate is constrained.
def upperGap : E := FranklS31TightRowOne.sq (m*tau)-(ent (FranklS31TightRowOne.sq (.coord 2))-k*FranklS31TightRowOne.sq (.coord 2))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem row_four_box_checked :
    (stress.interval cover).1=true ∧ ((97/5000:ℚ)≤(stress.interval cover).2.lo) ∧
    (upperGap.interval cover).1=true ∧ 0<(upperGap.interval cover).2.lo := by
  decide +kernel

theorem row_four_lower (f : Nat→ℝ) (hf : ∀ i,(cover i).Holds (f i)) :
    (97/5000:ℝ) ≤ stress.real f := by
  have H := interval_sound stress f cover hf row_four_box_checked.1
  have Q := (Rat.cast_le (K:=ℝ)).2 row_four_box_checked.2.1
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at Q
  exact Q.trans H.1

theorem row_four_net_box (f : Nat→ℝ) (hf : ∀ i,(cover i).Holds (f i))
    (debit : ℝ) (hdebit : debit≤264/10000) :
    -(7/1000:ℝ)≤stress.real f-debit := by
  linarith only [row_four_lower f hf,hdebit]

def weightedFeature : E :=
  let x := Expr.coord 1
  let y := Expr.coord 2
  let q := Expr.coord 0
  let w := (a0 q-a0 y)/(a0 x-a0 y)
  w*feat x+(1-w)*feat y
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem fourth_tile_probe_outside_feature_checked :
    (weightedFeature.interval cover).1=true ∧ (14/100:ℚ)<(weightedFeature.interval cover).2.lo := by
  decide +kernel

theorem fourth_tile_probe_outside_feature (f : Nat→ℝ) (hf : ∀ i,(cover i).Holds (f i)) :
    (0.140:ℝ)<weightedFeature.real f := by
  have H := interval_sound weightedFeature f cover hf fourth_tile_probe_outside_feature_checked.1
  have Q := (Rat.cast_lt (K:=ℝ)).2 fourth_tile_probe_outside_feature_checked.2
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at Q
  have K := Q.trans_le H.1
  convert K using 1 <;> norm_num

/-- The checker scales the square root by a rational factor to keep
the same fixed bisection interval. This is the source's exact root. -/
theorem row_four_scaled_sqrt_identity (d : ℝ) :
    2*Real.sqrt (d/4)=Real.sqrt d := by
  rw [←(show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq_eq_abs]; norm_num),←Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  congr 1
  ring

end FranklS31TightRowFour
#print axioms FranklS31TightRowFour.row_four_box_checked
#print axioms FranklS31TightRowFour.row_four_net_box

#print axioms FranklS31TightRowFour.fourth_tile_probe_outside_feature
