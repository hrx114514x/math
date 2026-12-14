import Suite.FranklV22ShiftMinorantConcavity
import Suite.FranklV22ShiftConcaveGlue

namespace FranklV22ShiftWholeConcavity
open Set Real FranklV22ShiftKernelJensen FranklV22ShiftKernelTail FranklV22ShiftMinorantD2
open FranklV22ShiftKernelGlue FranklV22ShiftActualMinorant FranklV22ShiftMinorantConcavity

theorem upper_concave {k a : ℝ} (ha : 0<a) (ha1 : a<1) (hSlope : K' k (a*a)≤0) :
    ConcaveOn ℝ (Icc a 1) (fun x => kfun k (x*x)) := by
  have ha2 : a*a<1 := by nlinarith [mul_pos ha (sub_pos.mpr ha1)]
  have hanti := K_antitone_after (mul_pos ha ha) ha2 hSlope
  have h_sq (x : ℝ) (hx : x∈Icc a 1) : x*x∈Icc (a*a) 1 := by
    have hxp := ha.le.trans hx.1
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (add_nonneg hxp ha.le)]
    · nlinarith [mul_nonneg hxp (sub_nonneg.mpr hx.2)]
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy b c hb hc hbc
  have hmean := (convex_Icc a (1:ℝ)) hx hy hb hc hbc
  have hc' := (K_concave k).2 (show x*x∈Icc (0:ℝ) 1 from
    ⟨mul_self_nonneg _,(h_sq x hx).2⟩) (show y*y∈Icc (0:ℝ) 1 from
    ⟨mul_self_nonneg _,(h_sq y hy).2⟩) hb hc hbc
  have hs' := (convex_Icc (a*a) (1:ℝ)) (h_sq x hx) (h_sq y hy) hb hc hbc
  change b*(x*x)+c*(y*y)∈Icc (a*a) 1 at hs'
  change b*x+c*y∈Icc a 1 at hmean
  change b*kfun k (x*x)+c*kfun k (y*y)≤kfun k (b*(x*x)+c*(y*y)) at hc'
  change b*kfun k (x*x)+c*kfun k (y*y)≤kfun k ((b*x+c*y)*(b*x+c*y))
  apply hc'.trans (hanti (h_sq _ hmean) hs' ?_)
  have he : (b*x+c*y)*(b*x+c*y) + b*c*(x-y)^2 = b*(x*x)+c*(y*y) := by
    linear_combination (b*x*x+c*y*y)*hbc
  linarith only [he,mul_nonneg (mul_nonneg hb hc) (sq_nonneg (x-y))]

/-- Concavity across the actual join for the two analytic pieces. -/
theorem whole_concave {k t a : ℝ} (ha : 0<a) (ha1 : a<1) (ht : 0<t)
    (hroot : kfun k (a*a)=t^2) (hSlope : K' k (a*a)≤0) :
    ConcaveOn ℝ (Icc 0 1) (minorant k t a) := by
  have hp : 0<kfun k (a*a) := by rw [hroot]; positivity
  have hL := lower_derivative (t := t) ha ha1 hp
  have he : lowerD k t a = K' k (a*a)*(2*a) := by
    unfold lowerD
    rw [hroot,sqrt_sq ht.le]
    field_simp [ht.ne']
    ring
  rw [he] at hL
  have hsq : HasDerivAt (fun y : ℝ => y*y) (2*a) a := by
    convert (hasDerivAt_id a).mul (hasDerivAt_id a) using 1
    simp only [id_eq,one_mul,mul_one]
    ring
  have haa : a*a<1 := by nlinarith [mul_pos ha (sub_pos.mpr ha1)]
  have hU := (K_derive (k:=k) (mul_pos ha ha) haa).comp (h := fun y : ℝ => y*y) a hsq
  have hv : lowerFn k t a=kfun k (a*a) := by
    unfold lowerFn
    rw [hroot,sqrt_sq ht.le]
    ring
  exact FranklV22ShiftConcaveGlue.concave_glue ha.le ha1.le
    (lower_concave ha ha1 ht hroot) (upper_concave ha ha1 hSlope)
    hv hL hU le_rfl

end FranklV22ShiftWholeConcavity
#print axioms FranklV22ShiftWholeConcavity.whole_concave
