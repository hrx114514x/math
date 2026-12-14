import Suite.FranklV22YZLateActualHighEdgeConstrained
import Suite.FranklV22YZEarlyActualCenter
import Suite.FranklV22YZLateOuterPairBoxes

namespace FranklV22YZLateActualBivariateRateCenter
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyActualCenter (centered actual_two_axis_centered_range)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap actual_closed_bend_dx)
open FranklV22YZLateActualHighEdgeConstrained (actual_weight_dy actual_gap_dy)
open FranklV22YZLateOuterPairBoxes (bend twoAtoms atom_expansion_exact atomicSite)

noncomputable def F (a coord base : ℝ) (s : ℝ→ℝ) (x y : ℝ) :=
  base+bend (s x) (s y) (a*gap x y) (weight coord x y)

noncomputable def rateDx (a coord : ℝ) (s : ℝ→ℝ) (x y localDX : ℝ) :=
  let w := weight coord x y
  let wx := -w*coordDerivative x/(A0 x-A0 y)
  let gx := 2*(y*coordDerivative (x*y)-x*coordDerivative (x*x))
  w*localDX+wx*(s x-s y+a*(1-2*w)*gap x y)+a*w*(1-w)*gx

noncomputable def rateDy (a coord : ℝ) (s : ℝ→ℝ) (x y localDY : ℝ) :=
  let w := weight coord x y
  let wy := -(1-w)*coordDerivative y/(A0 x-A0 y)
  let gy := 2*(x*coordDerivative (x*y)-y*coordDerivative (y*y))
  (1-w)*localDY+wy*(s x-s y+a*(1-2*w)*gap x y)+a*w*(1-w)*gy

theorem exact_rate_dx {a coord base x y dx : ℝ} {s : ℝ→ℝ}
    (X : x∈Ioo (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1) (K : A0 x≠A0 y)
    (S : HasDerivAt s dx x) :
    HasDerivAt (fun t=>F a coord base s t y) (rateDx a coord s x y dx) x :=
  (actual_closed_bend_dx s (b:=coord) (α:=a) X Y K S).const_add base

theorem exact_rate_dy {a coord base x y dy : ℝ} {s : ℝ→ℝ}
    (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioo (0:ℝ) 1) (K : A0 x≠A0 y)
    (S : HasDerivAt s dy y) :
    HasDerivAt (F a coord base s x) (rateDy a coord s x y dy) y := by
  have W := actual_weight_dy (b:=coord) Y K
  have G := (actual_gap_dy X Y).const_mul a
  have W' := (hasDerivAt_const y (1:ℝ)).sub W
  have T := (((W.mul_const (s x)).add (W'.mul S)).add ((W.mul W').mul G)).const_add base
  convert T using 1
  unfold rateDy
  ring

theorem actual_two_rate_value_eq {α γ m k τ δ β η extra q x y w : ℝ}
    (D : A0 x≠A0 y) (fit : w*A0 x+(1-w)*A0 y=A0 q) :
    twoAtoms α γ m k τ δ β η extra x y w =
      F α (A0 q) (γ*(k-τ^2)-extra-η) (atomicSite α γ m k τ δ β η) x y := by
  have E : weight (A0 q) x y=w := by
    unfold weight
    apply (div_eq_iff (sub_ne_zero.mpr D)).2
    rw [←fit]
    ring
  rw [atom_expansion_exact]
  unfold F
  rw [E]
  rfl

theorem actual_paired_signed_centered_range {a coord base : ℝ} {s : ℝ→ℝ}
    {V DX DY X Y : QInterval} {cx cy : ℚ} {x y : ℝ}
    (HX : Holds X x) (HY : Holds Y y)
    (CX : Holds X (cx:ℝ)) (CY : Holds Y (cy:ℝ))
    (VC : Holds V (F a coord base s (cx:ℝ) (cy:ℝ)))
    (X0 : ∀ u,Holds X u→u∈Ioo (0:ℝ) 1)
    (Y0 : ∀ v,Holds Y v→v∈Ioo (0:ℝ) 1)
    (SEP : ∀ u v,Holds X u→Holds Y v→A0 u≠A0 v)
    (DX0 : ∀ u v,Holds X u→Holds Y v→∃ d,HasDerivAt s d u ∧ Holds DX (rateDx a coord s u v d))
    (DY0 : ∀ u v,Holds X u→Holds Y v→∃ d,HasDerivAt s d v ∧ Holds DY (rateDy a coord s u v d)) :
    Holds (centered V DX DY X Y cx cy) (F a coord base s x y) := by
  apply actual_two_axis_centered_range (F a coord base s) HX HY CX CY VC
  · intro u v U V
    obtain ⟨d,E,K⟩ := DX0 u v U V
    exact ⟨_,K,exact_rate_dx (X0 u U) ⟨(Y0 v V).1,(Y0 v V).2.le⟩ (SEP u v U V) E⟩
  · intro u v U V
    obtain ⟨d,E,K⟩ := DY0 u v U V
    exact ⟨_,K,exact_rate_dy ⟨(X0 u U).1,(X0 u U).2.le⟩ (Y0 v V) (SEP u v U V) E⟩

end FranklV22YZLateActualBivariateRateCenter
#print axioms FranklV22YZLateActualBivariateRateCenter.actual_paired_signed_centered_range
#print axioms FranklV22YZLateActualBivariateRateCenter.actual_two_rate_value_eq
