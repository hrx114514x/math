import Suite.PPTV23GrowingSeedFormula
namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

/-- At h=0, after eliminating the last row and row i in the two-coordinate
collision chart, the remaining row j is exactly this rational residual. -/
theorem exact_pair_collision_residual_hzero (di dj sj v : ℂ) :
    let t₀ := -(di+dj)
    let w := t₀-sj
    let t := t₀+v
    let z := -t*di-di^2
    let yj := -v/(w+v)
    (z+t*dj+dj^2)*yj=-(dj-di)*v^2/(w+v) := by
  dsimp only
  rw [show -(-(di+dj)+v)*di-di^2+(-(di+dj)+v)*dj+dj^2=(dj-di)*v by ring]
  ring

theorem exact_pair_collision_bottom_hzero (di dj sj v : ℂ)
    (h : -(di+dj)-sj+v≠0) :
    let t₀ := -(di+dj)
    let w := t₀-sj
    let t := t₀+v
    let yj := -v/(w+v)
    (t-t₀)+(t-sj)*yj=0 := by
  dsimp only
  rw [show -(di+dj)+v-sj=-(di+dj)-sj+v by ring]
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ h]
  ring

theorem growingSeed_collision_h_coefficient {B : Type} [DecidableEq B] (d s : B→ℝ) (i j : B)
    (ne : i≠j) (si : s i= -(d i+d j)) (h : ℝ) :
    growingSeedQ d s h j i=h*((-(d i+d j)-s j)/(d j-d i)) := by
  simp only [growingSeedQ,Ne.symm ne,if_false,si,mul_div_assoc]

#print axioms exact_pair_collision_residual_hzero
#print axioms growingSeed_collision_h_coefficient
end
end LeanSuite.PPTSlot
