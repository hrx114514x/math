import Suite.FranklS31Directed

namespace FranklS31TightRowOne
open FranklS31Directed
abbrev E := Expr
def C (x : ℚ) : E := .rat x
instance : OfNat E n := ⟨C n⟩
instance : Add E := ⟨Expr.add⟩
instance : Sub E := ⟨Expr.sub⟩
instance : Mul E := ⟨Expr.mul⟩
instance : Div E := ⟨Expr.div⟩
instance : Neg E := ⟨fun a=>0-a⟩
def sq (a : E) : E := a*a
def ent (a : E) : E := -a*a.ln-(1-a)*(1-a).ln
def a0 (a : E) : E := ent a/a
def V (a : E) : E := -(1-a)*(1-a).ln/a
def hp (a : E) : E := (1-a).ln-a.ln

def m : E := C 0.6112
def z : E := sq m
def th : E := C ((0.5-(0.6112:ℚ)^2)/(0.6112-(0.6112:ℚ)^2)-0.014)
def r : E := 1-th
def mu : E := th*m+r*z
def energy : E := C 2.12392
def time : E := C 9.55
def nu : E := C (0.12875*1.2224/0.2224-1)
def A : E := (C 0.03*ent (C 0.25)+C 0.97*ent (C 0.125))/(-(C 0.5).ln)
def M : E := time+nu-A
def entropyPrice : E := time+nu+energy-(2*A-1)
def constantAtSourceMean : E :=
    -(time+nu+energy)*(ent z-ent m)-(2*A-1)*ent m+A*ent z+C 0.0010
def tau : E := C 0.6465265
def eta : E := C 0.0099858
def slope : E := C 0.1329314
def k0 : E := hp z-hp mu
def k : E := k0-slope
def hdelta : E := C 0.5*th/(r*energy)
def charge : E := C 0.09*hdelta
def shiftD : E := 2*charge/(m*tau+(.sqrt (sq (m*tau)-charge)))
def price (u : E) : E :=
  let d := u-C 0.1035
  sq d/C 0.015095317+C 0.0099923*d
def feat (u : E) : E := a0 (C 0.91*u)-a0 u+(C 0.91).ln

def tailPoly (u : E) : E :=
  C (-2.37168666714)+u*(C 0.96047986720+u*(C 0.48023993360+u*(C 0.28814396016+u*
    (C (-0.79878555858)+u*(C (-0.14427793971)+u*(C 0.10290855720+u*(C 0.08003998893+
      u*C 0.06403199115)))))))
def P (u : E) : E := (M+C 0.87125)*(1-V u)-u*tailPoly u
def fixed (q : E) : E :=
    (constantAtSourceMean+C (-0.27940238638))/z+(2*M-entropyPrice/m)*a0 q+
    M+C 0.87125+C 0.78112610634+energy*(k-sq tau)-eta-
    Expr.join (price (C 0.094)) (price (C 0.113))

def commonLow (x : E) : E :=
  let d := a0 (sq x)-k
  let u := Expr.sqrt d
  2*tau*u+(Expr.meet 0 (hdelta-shiftD*u))/m
def commonHigh (y : E) : E := y*(a0 (sq y)-k)/m+m*sq tau/y
def site (x com : E) : E := -2*M*V x-P (sq x)+energy*com+eta*m/x

/-- Source net of rank price, without subtracting the yet-independent
rank-conjugate target.  At the probe x uses the free/hinge side, y the constrained side. -/
def numerator (q x y : E) : E :=
  let w := (a0 q-a0 y)/(a0 x-a0 y)
  z*(fixed q+w*site x (commonLow x)+(1-w)*site y (commonHigh y)+
    w*(1-w)*(P (sq x)+P (sq y)-2*P (x*y))+price (w*feat x+(1-w)*feat y))

def stress : E := numerator (.coord 0) (.coord 1) (.coord 2)
def cover : Nat→Box
  | 0 => ⟨0.852480000,0.852480001⟩
  | 1 => ⟨0.763939999,0.763940001⟩
  | 2 => ⟨0.936219999,0.936220001⟩
  | _ => Box.point 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- The independent directed checker is evaluated by the kernel. -/
theorem small_box_checked :
    (stress.interval cover).1=true ∧ ((69/10000:ℚ)≤(stress.interval cover).2.lo) := by
  decide +kernel

theorem stress_box_lower (f : Nat→ℝ) (hf : ∀ i,(cover i).Holds (f i)) :
    (69/10000:ℝ) ≤ stress.real f := by
  have H := interval_sound stress f cover hf small_box_checked.1
  have Q := (Rat.cast_le (K:=ℝ)).2 small_box_checked.2
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at Q
  exact Q.trans H.1

def stressCoverWide : Nat→Box
  | 0 => ⟨0.85248,0.8524801⟩
  | 1 => ⟨0.7639399,0.7639401⟩
  | 2 => ⟨0.9362199,0.9362201⟩
  | _ => Box.point 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem wider_box_checked :
    (stress.interval stressCoverWide).1=true ∧
      ((69/10000:ℚ)≤(stress.interval stressCoverWide).2.lo) := by
  decide +kernel

theorem stress_wider_box_lower (f : Nat→ℝ) (hf : ∀ i,(stressCoverWide i).Holds (f i)) :
    (69/10000:ℝ) ≤ stress.real f := by
  have H := interval_sound stress f stressCoverWide hf wider_box_checked.1
  have Q := (Rat.cast_le (K:=ℝ)).2 wider_box_checked.2
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at Q
  exact Q.trans H.1

theorem strengthened_net_beyond_local_debit (f : Nat→ℝ) (h : ∀ i,(stressCoverWide i).Holds (f i))
    (debit : ℝ) (hdebit : debit≤87/10000) : -(18/10000:ℝ)≤stress.real f-debit := by
  linarith only [stress_wider_box_lower f h,hdebit]

def branchGap (x : E) : E := ent (sq x)-k*sq x-sq (m*tau)
def branchX : E := branchGap (.coord 1)
def branchY : E := -branchGap (.coord 2)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem real_branches_checked :
    (branchX.interval stressCoverWide).1=true ∧ 0<(branchX.interval stressCoverWide).2.lo ∧
    (branchY.interval stressCoverWide).1=true ∧ 0<(branchY.interval stressCoverWide).2.lo := by
  decide +kernel

theorem stress_wider_box_uses_source_piece (f : Nat→ℝ)
    (hf : ∀ i,(stressCoverWide i).Holds (f i)) :
    0<branchX.real f ∧ 0<branchY.real f := by
  have X := interval_sound branchX f stressCoverWide hf real_branches_checked.1
  have Y := interval_sound branchY f stressCoverWide hf real_branches_checked.2.2.1
  have LX : (0:ℝ)<((branchX.interval stressCoverWide).2.lo:ℝ) := by
    exact_mod_cast real_branches_checked.2.1
  have LY : (0:ℝ)<((branchY.interval stressCoverWide).2.lo:ℝ) := by
    exact_mod_cast real_branches_checked.2.2.2
  exact ⟨LX.trans_le X.1,LY.trans_le Y.1⟩

def rightCover : Nat→Box
  | 0 => ⟨0.855599999,0.8556⟩
  | 1 => ⟨0.763939999,0.763940001⟩
  | 2 => ⟨0.936219999,0.936220001⟩
  | _ => Box.point 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem right_box_checked :
    (stress.interval rightCover).1=true ∧ ((65/10000:ℚ)≤(stress.interval rightCover).2.lo) := by
  decide +kernel

theorem right_stress_box_lower (f : Nat→ℝ) (hf : ∀ i,(rightCover i).Holds (f i)) :
    (65/10000:ℝ) ≤ stress.real f := by
  have H := interval_sound stress f rightCover hf right_box_checked.1
  have Q := (Rat.cast_le (K:=ℝ)).2 right_box_checked.2
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at Q
  simpa only [show (65/10000:ℝ)=13/2000 by norm_num] using Q.trans H.1

theorem strengthened_net_beyond_right_local_debit (f : Nat→ℝ) (h : ∀ i,(rightCover i).Holds (f i))
    (debit : ℝ) (hdebit : debit≤83/10000) : -(18/10000:ℝ)≤stress.real f-debit := by
  linarith only [right_stress_box_lower f h,hdebit]

end FranklS31TightRowOne
#print axioms FranklS31TightRowOne.small_box_checked
#print axioms FranklS31TightRowOne.stress_box_lower

#print axioms FranklS31TightRowOne.stress_wider_box_lower
#print axioms FranklS31TightRowOne.strengthened_net_beyond_local_debit

#print axioms FranklS31TightRowOne.stress_wider_box_uses_source_piece

#print axioms FranklS31TightRowOne.right_stress_box_lower
#print axioms FranklS31TightRowOne.strengthened_net_beyond_right_local_debit
