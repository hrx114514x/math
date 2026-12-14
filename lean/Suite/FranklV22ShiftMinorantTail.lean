import Suite.FranklV10ShiftTwoAtom
import Mathlib.Analysis.Calculus.MeanValue

namespace FranklV22ShiftMinorantTail
open Set

def crossDefect (f : ℝ→ℝ) (x y : ℝ) : ℝ := f (x^2)+f (y^2)-2*f (x*y)

/-- The upper-branch cross-defect is decreasing once the larger squared
node passes the maximizer. The needed hypotheses are exactly the derivative
signs of the kernel and antitonicity of p*f'(p) after the maximizer. -/
theorem crossDefect_antitone_tail (f f' : ℝ→ℝ) {x y₀ m : ℝ}
    (hx : 0≤x) (hy₀ : 0<y₀) (hxy : x≤y₀) (hm : m≤y₀^2)
    (hd : ∀ z, HasDerivAt f (f' z) z)
    (hn : ∀ z∈Ici m,f' z≤0) (hp : ∀ z∈Iic m,0≤f' z)
    (hanti : AntitoneOn (fun z => z*f' z) (Ici m)) :
    AntitoneOn (crossDefect f x) (Ici y₀) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro y _
    exact (((hasDerivAt_const y (f (x^2))).add
      ((hd _).comp y ((hasDerivAt_id y).pow 2))).sub
      (((hd _).comp y ((hasDerivAt_id y).const_mul x)).const_mul 2)).continuousAt.continuousWithinAt
  · intro y hy
    have hh := (((hasDerivAt_const y (f (x^2))).add
      ((hd _).comp y ((hasDerivAt_id y).pow 2))).sub
      (((hd _).comp y ((hasDerivAt_id y).const_mul x)).const_mul 2)).differentiableAt
    exact hh.differentiableWithinAt
  · intro y hy
    have hyy : y₀≤y := by
      have hh := interior_subset hy
      exact hh
    have hy' : 0<y := hy₀.trans_le hyy
    have hxy' : x≤y := hxy.trans hyy
    have hmy : m≤y^2 := hm.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hyy) (show 0≤y+y₀ by positivity)])
    have hT : y^2*f' (y^2)≤(x*y)*f' (x*y) := by
      by_cases h : m≤x*y
      · exact hanti h hmy (by nlinarith [mul_le_mul_of_nonneg_right hxy' hy'.le])
      · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hn _ hmy)).trans
          (mul_nonneg (mul_nonneg hx hy'.le) (hp _ (le_of_not_ge h)))
    have hh := (((hasDerivAt_const y (f (x^2))).add
      ((hd _).comp y ((hasDerivAt_id y).pow 2))).sub
      (((hd _).comp y ((hasDerivAt_id y).const_mul x)).const_mul 2)).deriv
    change deriv (crossDefect f x) y≤_
    unfold crossDefect
    simp only [Function.comp_apply,id_eq] at hh
    rw [hh]
    have hz : y*f' (y^2)≤x*f' (x*y) := by
      apply le_of_mul_le_mul_left _ hy'
      nlinarith only [hT]
    simp only [Nat.cast_ofNat,zero_add,one_mul,pow_one]
    norm_num at *
    nlinarith only [hz]

/-- If both atoms lie on the upper branch, the cross defect is
nonpositive from the diagonal, hence the two-point criterion closes. -/
theorem upper_branch_cross_nonpos (f : ℝ→ℝ) {x y : ℝ}
    (hxy : x≤y) (h : AntitoneOn (crossDefect f x) (Ici x)) :
    crossDefect f x y≤0 := by
  apply (h (show x∈Ici x from mem_Ici.mpr le_rfl) (show y∈Ici x from mem_Ici.mpr hxy) hxy).trans
  unfold crossDefect
  rw [pow_two]
  ring_nf
  exact le_rfl

end FranklV22ShiftMinorantTail
#print axioms FranklV22ShiftMinorantTail.crossDefect_antitone_tail
#print axioms FranklV22ShiftMinorantTail.upper_branch_cross_nonpos
