import Suite.FranklV22ShiftAnalyticTableHU

namespace FranklV22YZFinePair
open Real

/-- Literal YZ v1 Lemma 8.16: the fine product forecast lies in the stated
count interval. This is not licensed for a coarse conditional mean. -/
theorem fine_pair {x y : ℝ} (hx : 0≤x) (hx1 : x≤1) (hy : 0≤y) (hy1 : y≤1) :
    let p := x*y
    let t := x+y-2*x*y
    2*sqrt p*(1-sqrt p)≤t ∧ t≤1-p := by
  dsimp only
  have hh : 2*sqrt (x*y)≤x+y := by
    have hs := sq_sqrt (mul_nonneg hx hy)
    have hSq : (2*sqrt (x*y))^2≤(x+y)^2 := by
      nlinarith only [hs,sq_nonneg (x-y)]
    exact le_of_pow_le_pow_left₀ (n:=2) (by decide) (add_nonneg hx hy) hSq
  constructor
  · nlinarith only [hh,sq_sqrt (mul_nonneg hx hy)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]

/-- A literal two-state mixture of fine pairs (0,0) and (1,0) witnesses
the failure of the same lower constraint after coarsening. -/
theorem coarse_pair_not_fine :
    (0:ℝ)<2*sqrt ((0+1)/2)*(1-sqrt ((0+1)/2)) := by
  have hr : 0<sqrt ((0+1)/2:ℝ) := by positivity
  have hst : sqrt ((0+1)/2:ℝ)<1 := by
    apply lt_of_pow_lt_pow_left₀ (n:=2) zero_le_one
    rw [sq_sqrt (by norm_num)]
    norm_num
  exact mul_pos (mul_pos (by norm_num) hr) (sub_pos.mpr hst)

end FranklV22YZFinePair
#print axioms FranklV22YZFinePair.fine_pair
