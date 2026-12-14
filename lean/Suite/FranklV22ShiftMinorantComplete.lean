import Suite.FranklV22ShiftActualMinorant

namespace FranklV22ShiftMinorantComplete
open Real Set Finset FranklV22ShiftKernelJensen FranklV22ShiftKernelTail FranklV22ShiftKernelGlue
open FranklV22ShiftJoinNumbers FranklV22ShiftJoin FranklV22ShiftCommonCell FranklV22ShiftExtremeSupport
open FranklV22ShiftKernel FranklV22ShiftActualMinorant

theorem defect_bound_sorted {k t a x y : ℝ}
    (ha : 0<a) (ha1 : a<1) (ht : 0≤t)
    (hroot : kfun k (a*a)=t^2) (hSlope : K' k (a*a)≤0)
    (hx : 0≤x) (hxy : x≤y) (hy1 : y≤1) :
    defect k x y ≤
      (sqrt (kfun k (x*x)-minorant k t a x)+sqrt (kfun k (y*y)-minorant k t a y))^2 := by
  have hy : 0≤y := hx.trans hxy
  have hxx (z : ℝ) (hz : 0≤z) (hza : z≤a) : 0≤kfun k (z*z) := by
    have hsa : a*a≤1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1.le)]
    refine K_nonneg_before (mul_pos ha ha) hsa (mul_nonneg hz hz) ?_ ?_
    · nlinarith [mul_nonneg (sub_nonneg.mpr hza) (add_nonneg hz ha.le)]
    · rw [hroot]; positivity
  by_cases hya : y≤a
  · have hxa := hxy.trans hya
    have hX := hxx x hx hxa
    have hY := hxx y hy hya
    exact lower_pair ht hxa hya hX hY (lower_geometric hx hy (hxy.trans hy1) hy1 hX hY)
  by_cases hxa : x≤a
  · have hX := hxx x hx hxa
    exact mixed_pair ht hxa (lt_of_not_ge hya) hroot hX
      (lower_geometric hx ha.le (hxy.trans hy1) ha1.le hX (by rw [hroot]; positivity))
      (tail_nonneg_x hx ha hxa ha1 (le_of_not_ge hya) hy1 hSlope)
  have hax := lt_of_not_ge hxa
  apply upper_pair hax (lt_of_not_ge hya)
  by_cases hX : x=1
  · have hY : y=1 := le_antisymm hy1 (hX ▸ hxy)
    simp [hX,hY,defect] <;> linarith
  · have hx1 := lt_of_le_of_ne (hxy.trans hy1) hX
    have hxp := ha.trans hax
    have hA : a*a<1 := by nlinarith [mul_pos ha (sub_pos.mpr ha1)]
    have hX' : x*x<1 := by nlinarith [mul_pos hxp (sub_pos.mpr hx1)]
    have hSlope' : K' k (x*x)≤0 := (K'_antitone k ⟨mul_pos ha ha,hA⟩
      ⟨mul_pos hxp hxp,hX'⟩ (by nlinarith [mul_pos (sub_pos.mpr hax) (add_pos ha hxp)])).trans hSlope
    have hD := tail_nonneg_x hxp.le hxp le_rfl hx1 hxy hy1 hSlope'
    calc
      _ ≤ defect k x x := hD
      _ = 0 := by unfold defect; ring

/-- SHIFT §3 common-cell minorant, using the actual scalar constants and
the actual join. Unlike the preceding generic lemma, no pair tests or
preprint-derived analytic assumptions are hypotheses. -/
theorem actual_common_cell {J : Type*} [Fintype J] [DecidableEq J] :
    ∃ a, 0<a ∧ a<1 ∧ kfun kappa (a*a)=0.38 ∧
    ∀ (x p : J→ℝ) (m : ℝ), (∀ i,0≤x i ∧ x i≤1) → p∈meanSimplex x m →
      0≤functional (kfun kappa) x (minorant kappa (sqrt 0.38) a ∘ x) p := by
  obtain ⟨a,ha,ha1,_,hroot,hSlope⟩ := exists_join
  have hR : kfun kappa (a*a)=(sqrt (0.38:ℝ))^2 := by rw [sq_sqrt (by norm_num),hroot]
  refine ⟨a,ha,ha1,hroot,?_⟩
  intro x p m hx hp
  apply cell_minorant x _ p kappa m hx hp
  · intro i
    apply diagonal_gap
    intro hh
    have hs : a*a≤1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1.le)]
    refine K_nonneg_before (mul_pos ha ha) hs (mul_nonneg (hx i).1 (hx i).1) ?_ ?_
    · nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (hx i).1 ha.le)]
    · rw [hroot]; norm_num
  · intro i j
    rcases le_total (x i) (x j) with hij | hji
    · exact defect_bound_sorted ha ha1 (sqrt_nonneg _) hR hSlope.le (hx i).1 hij (hx j).2
    · have hh := defect_bound_sorted ha ha1 (sqrt_nonneg _) hR hSlope.le (hx j).1 hji (hx i).2
      simpa only [defect,add_comm,mul_comm (x j) (x i),Function.comp_apply] using hh

end FranklV22ShiftMinorantComplete
#print axioms FranklV22ShiftMinorantComplete.actual_common_cell
