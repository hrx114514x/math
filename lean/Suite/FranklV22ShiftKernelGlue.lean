import Suite.FranklV22ShiftKernelJensen
import Suite.FranklV22ShiftMinorantTail

namespace FranklV22ShiftKernelGlue
open Real Set FranklV22ShiftKernelJensen
open FranklV10ShiftTwoAtom FranklV22ShiftMinorantTail

noncomputable def minorant (k t a x : ℝ) :=
  if x≤a then 2*t*sqrt (kfun k (x*x))-t^2 else kfun k (x*x)

/-- The lower branch is below its diagonal kernel by a square. -/
theorem diagonal_gap {k t a x : ℝ} (hu : x≤a → 0≤kfun k (x*x)) :
    0≤kfun k (x*x)-minorant k t a x := by
  unfold minorant
  split_ifs with hx
  · rw [show kfun k (x*x)-(2*t*sqrt (kfun k (x*x))-t^2) =
        (sqrt (kfun k (x*x))-t)^2 by
        rw [sub_sq,sq_sqrt (hu hx)]; ring]
    positivity
  · simp

theorem lower_pair {k t a x y : ℝ} (ht : 0≤t)
    (hx : x≤a) (hy : y≤a) (hxx : 0≤kfun k (x*x)) (hyy : 0≤kfun k (y*y))
    (hgeo : sqrt (kfun k (x*x))*sqrt (kfun k (y*y))≤kfun k (x*y)) :
    kfun k (x*x)+kfun k (y*y)-2*kfun k (x*y) ≤
      (sqrt (kfun k (x*x)-minorant k t a x)+sqrt (kfun k (y*y)-minorant k t a y))^2 := by
  simp only [minorant,if_pos hx,if_pos hy]
  exact lower_branch_cross_defect ht hxx hyy hgeo

/-- Keep a lower-branch node fixed, and move the other node upward from
the join. The second square-root gap stays exactly zero. -/
theorem mixed_pair {k t a x y : ℝ} (ht : 0≤t)
    (hx : x≤a) (ha : a<y) (hroot : kfun k (a*a)=t^2)
    (hxx : 0≤kfun k (x*x))
    (hgeo : sqrt (kfun k (x*x))*sqrt (kfun k (a*a))≤kfun k (x*a))
    (htail : kfun k (x*x)+kfun k (y*y)-2*kfun k (x*y) ≤
             kfun k (x*x)+kfun k (a*a)-2*kfun k (x*a)) :
    kfun k (x*x)+kfun k (y*y)-2*kfun k (x*y) ≤
      (sqrt (kfun k (x*x)-minorant k t a x)+sqrt (kfun k (y*y)-minorant k t a y))^2 := by
  have h₀ := lower_pair ht hx le_rfl hxx (hroot.symm ▸ sq_nonneg t) hgeo
  have hAt : minorant k t a a=kfun k (a*a) := by
    simp only [minorant,if_pos le_rfl,hroot,sqrt_sq ht]
    ring
  rw [hAt,sub_self,sqrt_zero,add_zero] at h₀
  simpa only [hAt,sub_self,sqrt_zero,add_zero,minorant,if_neg (not_le.mpr ha),if_pos hx] using htail.trans h₀

theorem upper_pair {k t a x y : ℝ} (hx : a<x) (hy : a<y)
    (h : kfun k (x*x)+kfun k (y*y)-2*kfun k (x*y) ≤ 0) :
    kfun k (x*x)+kfun k (y*y)-2*kfun k (x*y) ≤
      (sqrt (kfun k (x*x)-minorant k t a x)+sqrt (kfun k (y*y)-minorant k t a y))^2 := by
  simpa [minorant,not_le.mpr hx,not_le.mpr hy] using h

end FranklV22ShiftKernelGlue
#print axioms FranklV22ShiftKernelGlue.mixed_pair
