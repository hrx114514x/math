import Suite.FranklV10ShiftAssembly

namespace FranklV10ShiftTwoAtom
open Real

/-- The exact two-point check in SHIFT §3: the proposed cross-term
bound forces the surplus to dominate an explicit nonnegative square. -/
theorem two_atom_minorant_square {a b u v w lx ly : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    (hx : 0≤u-lx) (hy : 0≤w-ly)
    (hcross : u+w-2*v ≤ (sqrt (u-lx)+sqrt (w-ly))^2) :
    (a*sqrt (u-lx)-b*sqrt (w-ly))^2 ≤
      a^2*u+2*a*b*v+b^2*w-(a*lx+b*ly) := by
  have hsx := sq_sqrt hx
  have hsy := sq_sqrt hy
  have ht := mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)
  have he₁ : a^2+a*b=a := by nlinarith [congrArg (fun x : ℝ => a*x) hab]
  have he₂ : b^2+a*b=b := by nlinarith [congrArg (fun x : ℝ => b*x) hab]
  calc
    _ = a^2*(u-lx)+b^2*(w-ly)-2*a*b*(sqrt (u-lx)*sqrt (w-ly)) := by
      rw [sub_sq]
      ring_nf
      linear_combination a^2*hsx+b^2*hsy
    _ = a*(u-lx)+b*(w-ly)-a*b*(sqrt (u-lx)+sqrt (w-ly))^2 := by
      rw [add_sq]
      linear_combination (u-lx)*he₁+(w-ly)*he₂+a*b*hsx+a*b*hsy
    _ ≤ a*(u-lx)+b*(w-ly)-a*b*(u+w-2*v) := by linarith only [ht]
    _ = _ := by linear_combination -u*he₁-w*he₂

/-- Geometric kernel lower bound implies the required cross-defect
bound when both nodes use the square-root branch. -/
theorem lower_branch_cross_defect {u v w t : ℝ}
    (ht : 0≤t) (hu : 0≤u) (hw : 0≤w)
    (hv : sqrt u*sqrt w≤v) :
    let lx := 2*t*sqrt u-t^2
    let ly := 2*t*sqrt w-t^2
    u+w-2*v≤(sqrt (u-lx)+sqrt (w-ly))^2 := by
  dsimp only
  have eu : u-(2*t*sqrt u-t^2)=(sqrt u-t)^2 := by rw [sub_sq,sq_sqrt hu]; ring
  have ew : w-(2*t*sqrt w-t^2)=(sqrt w-t)^2 := by rw [sub_sq,sq_sqrt hw]; ring
  rw [eu,ew,sqrt_sq_eq_abs,sqrt_sq_eq_abs]
  have ht' : |sqrt u-sqrt w|≤|sqrt u-t|+|sqrt w-t| := by
    have h := abs_sub_le (sqrt u-t) 0 (sqrt w-t)
    rw [sub_zero,zero_sub,abs_neg] at h
    ring_nf at h ⊢
    exact h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  rw [sq_abs,sub_sq,sq_sqrt hu,sq_sqrt hw] at hsq
  linarith

end FranklV10ShiftTwoAtom
#print axioms FranklV10ShiftTwoAtom.two_atom_minorant_square
#print axioms FranklV10ShiftTwoAtom.lower_branch_cross_defect
