import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Pratt
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Bounded C¹ tests with derivative Lipschitz constant at most one.
Boundedness lets the inequalities survive closed convex hulls in the
weak topology without any second-moment convergence of those hulls. -/
structure PrattBoundedSmoothTest where
  f : ℝ → ℝ
  d : ℝ → ℝ
  deriv : ∀ x, HasDerivAt f (d x) x
  bound : ∃ C : ℝ, ∀ x, |f x| ≤ C
  lip : ∀ x y, |d x-d y| ≤ |x-y|

theorem PrattBoundedSmoothTest.cont (F : PrattBoundedSmoothTest) : Continuous F.f :=
  continuous_iff_continuousAt.2 fun x => (F.deriv x).continuousAt

/-- For shifting and scaling one summand in an independent sum. -/
def PrattBoundedSmoothTest.affine (F : PrattBoundedSmoothTest) (b a : ℝ) (ha : 0<a) :
    PrattBoundedSmoothTest where
  f x := F.f (b+a*x)/(a*a)
  d x := a*F.d (b+a*x)/(a*a)
  deriv x := by
    have h : HasDerivAt (fun x : ℝ=>b+a*x) a x := by
      simpa using (((hasDerivAt_id x).const_mul a).const_add b)
    simpa [mul_comm] using ((F.deriv (b+a*x)).comp x h).div_const (a*a)
  bound := by
    obtain ⟨C,hC⟩ := F.bound
    refine ⟨C/(a*a),fun x=>?_⟩
    rw [abs_div,abs_of_pos (mul_pos ha ha)]
    exact div_le_div_of_nonneg_right (hC _) (mul_pos ha ha).le
  lip x y := by
    have A : (0:ℝ) < a*a := mul_pos ha ha
    rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_of_pos ha,abs_of_pos A]
    apply (div_le_iff₀ A).2
    calc
      _ ≤ a*|(b+a*x)-(b+a*y)| := mul_le_mul_of_nonneg_left (F.lip _ _) ha.le
      _ = _ := by rw [show (b+a*x)-(b+a*y)=a*(x-y) by ring, abs_mul, abs_of_pos ha]; ring

/-- The first two moments bound differences of all normalized tests:
the linear part vanishes when the two measures have the same mean. -/
theorem PrattBoundedSmoothTest.taylor_bound (F : PrattBoundedSmoothTest) (x : ℝ) :
    |F.f x-F.f 0-F.d 0*x| ≤ x^2 := by
  let e := fun t : ℝ=>F.f t-F.f 0-F.d 0*t
  have D (t : ℝ) : HasDerivAt e (F.d t-F.d 0) t := by
    unfold e
    simpa using (((F.deriv t).sub_const (F.f 0)).sub ((hasDerivAt_id t).const_mul (F.d 0)))
  have C : Continuous e := continuous_iff_continuousAt.2 fun t => (D t).continuousAt
  have E0 : e 0=0 := by simp [e]
  change |e x|≤x^2
  rcases lt_trichotomy 0 x with hx|hx|hx
  · obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope e (fun t => F.d t-F.d 0) hx
        C.continuousOn (fun t _=>D t)
    rw [E0,sub_zero,sub_zero] at h
    have X : e x=(F.d y-F.d 0)*x := ((eq_div_iff hx.ne').1 h).symm
    rw [X,abs_mul,abs_of_pos hx,pow_two]
    refine mul_le_mul_of_nonneg_right ((F.lip y 0).trans ?_) hx.le
    rw [sub_zero,abs_of_pos hy.1]; exact hy.2.le
  · simp [←hx,E0]
  · obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope e (fun t => F.d t-F.d 0) hx
        C.continuousOn (fun t _=>D t)
    rw [E0,zero_sub,zero_sub] at h
    have X : e x=(F.d y-F.d 0)*x := by
      have T := (eq_div_iff (neg_ne_zero.mpr hx.ne)).1 h
      linarith only [T]
    rw [X,abs_mul,abs_of_neg hx,show x^2=(-x)*(-x) by ring]
    refine mul_le_mul_of_nonneg_right ((F.lip y 0).trans ?_) (neg_nonneg.mpr hx.le)
    rw [sub_zero,abs_of_neg hy.2]; exact neg_le_neg hy.1.le

private theorem inv_quad_lip (x y : ℝ) :
    |(1+x^2)⁻¹-(1+y^2)⁻¹|≤|x-y| := by
  have X : 0<1+x^2 := by positivity
  have Y : 0<1+y^2 := by positivity
  have V : |x+y| ≤ (1+x^2)*(1+y^2) := by
    calc
      |x+y| ≤ |x|+|y| := abs_add_le _ _
      _ ≤ (1+x^2)*(1+y^2) := by
        nlinarith [sq_nonneg (|x|-1),sq_nonneg (|y|-1),sq_abs x,sq_abs y,
          mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  rw [show (1+x^2)⁻¹-(1+y^2)⁻¹=(y-x)*(x+y)/((1+x^2)*(1+y^2)) by
    field_simp [X.ne',Y.ne']; ring]
  rw [abs_div,abs_of_pos (mul_pos X Y),abs_mul,abs_sub_comm y x]
  exact (div_le_iff₀ (mul_pos X Y)).2 (mul_le_mul_of_nonneg_left V (abs_nonneg _))

def prattArctanSmoothTest : PrattBoundedSmoothTest where
  f := Real.arctan
  d x := (1+x^2)⁻¹
  deriv := Real.hasDerivAt_arctan'
  bound := ⟨Real.pi/2,fun x=>abs_le.2
    ⟨(Real.neg_pi_div_two_lt_arctan x).le,(Real.arctan_lt_pi_div_two x).le⟩⟩
  lip := inv_quad_lip

end
end Pratt

#print axioms Pratt.PrattBoundedSmoothTest.affine
#print axioms Pratt.PrattBoundedSmoothTest.taylor_bound
#print axioms Pratt.prattArctanSmoothTest
