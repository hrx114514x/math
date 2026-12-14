import Suite.FranklV22YZLateOuterPairBoxes
import Suite.FranklV22YZEarlyTangent
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FranklV22YZLateActualPairDerivative
open Real Set
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZLateOuterPairBoxes (bend)

noncomputable def coordDerivative (x : ℝ) := log (1-x)/x^2
noncomputable def weight (b x y : ℝ) := (b-A0 y)/(A0 x-A0 y)
noncomputable def gap (x y : ℝ) := 2*A0 (x*y)-A0 (x*x)-A0 (y*y)

theorem actual_weight_dx {b x y : ℝ} (X : x∈Ioo (0:ℝ) 1) (D : A0 x≠A0 y) :
    HasDerivAt (fun t=>weight b t y)
      (-weight b x y*coordDerivative x/(A0 x-A0 y)) x := by
  have H := (hasDerivAt_const x (b-A0 y)).div
    ((A0_derivative x X).sub_const (A0 y)) (sub_ne_zero.mpr D)
  convert H using 1
  unfold weight coordDerivative
  field_simp [sub_ne_zero.mpr D]
  ring

theorem actual_gap_dx {x y : ℝ} (X : x∈Ioo (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1) :
    HasDerivAt (fun t=>gap t y)
      (2*(y*coordDerivative (x*y)-x*coordDerivative (x*x))) x := by
  have xy : x*y∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos X.1 Y.1,((mul_le_of_le_one_right X.1.le Y.2).trans_lt X.2)⟩
  have xx : x*x∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos X.1 X.1,(mul_le_of_le_one_right X.1.le X.2.le).trans_lt X.2⟩
  have P := ((A0_derivative _ xy).comp x ((hasDerivAt_id x).mul_const y)).const_mul 2
  have U : HasDerivAt (fun z : ℝ=>z*z) (x+x) x := by
    simpa only [id_eq,one_mul,mul_one] using (hasDerivAt_id x).mul (hasDerivAt_id x)
  have Q := (A0_derivative _ xx).comp x (h:=fun z : ℝ=>z*z) U
  have H := (P.sub Q).sub_const (A0 (y*y))
  convert H using 1
  unfold coordDerivative
  simp only [id_eq,one_mul,mul_one]
  ring

theorem actual_closed_bend_dx (site : ℝ→ℝ) {b x y α dx : ℝ}
    (X : x∈Ioo (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1) (D : A0 x≠A0 y)
    (S : HasDerivAt site dx x) :
    let w := weight b x y
    let wx := -w*coordDerivative x/(A0 x-A0 y)
    let gx := 2*(y*coordDerivative (x*y)-x*coordDerivative (x*x))
    HasDerivAt (fun t=>bend (site t) (site y) (α*gap t y) (weight b t y))
      (w*dx+wx*(site x-site y+α*(1-2*w)*gap x y)+α*w*(1-w)*gx) x := by
  dsimp only
  have W := actual_weight_dx (b:=b) X D
  have G := (actual_gap_dx X Y).const_mul α
  have W' := (hasDerivAt_const x (1:ℝ)).sub W
  have H := ((W.mul S).add (W'.mul_const (site y))).add ((W.mul W').mul G)
  convert H using 1
  ring

end FranklV22YZLateActualPairDerivative
#print axioms FranklV22YZLateActualPairDerivative.actual_closed_bend_dx
