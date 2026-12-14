import Suite.FranklV22ShiftLateScalar
import Suite.FranklV22ShiftMinorantComplete

namespace FranklV22ShiftCommonLate
open Real Finset FranklV22ShiftKernelJensen FranklV22ShiftKernelTail FranklV22ShiftKernelGlue
open FranklV22ShiftJoinNumbers FranklV22ShiftJoin FranklV22ShiftExtremeSupport
open FranklV22ShiftActualMinorant FranklV22ShiftMinorantComplete FranklV22ShiftCommonCell
open FranklV22ShiftKernel FranklV22ShiftLateScalar FranklV22ShiftMeshOptimize

/-- The late scalar formula (4) with the actual finite conditional-cell
joint law for the two forecasts and no minorant premise. The public-cell
mixture has the specified forecast marginal. -/
theorem actual_late_scalar_common {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]
    (x p : I→ℝ) (q : T→I→ℝ) (w m : T→ℝ)
    (hx : ∀ i,0≤x i ∧ x i≤1) (hp : p∈meanSimplex x (0.6112:ℝ))
    (hfloor : (0.295:ℝ)≤∑ i,p i*binEntropy (x i))
    (hq : ∀ t,q t∈meanSimplex x (m t)) (hw : ∀ t,0≤w t)
    (hm : ∀ i,∑ t,w t*q t i=p i) :
    let C := ∑ t,w t*(∑ i,∑ j,q t i*q t j*kfun kappa (x i*x j))
    (-0.0039:ℝ)<
      -theta*(1+0.1)*0.0074+γ*realR+(1-theta)*
      ((1+0.1)*(∑ i,∑ j,p i*p j*binEntropy (x i*x j))+
        γ*C-(1+0.1+γ)*(∑ i,p i*binEntropy (x i))) := by
  obtain ⟨a,ha,ha1,_,hroot,hSlope⟩ := exists_join
  have hR : kfun kappa (a*a)=(sqrt (0.38:ℝ))^2 := by rw [sq_sqrt (by norm_num),hroot]
  let L := minorant kappa (sqrt 0.38) a
  let C := ∑ t,w t*(∑ i,∑ j,q t i*q t j*kfun kappa (x i*x j))
  have hCell (t : T) : 0≤functional (kfun kappa) x (L ∘ x) (q t) := by
    apply cell_minorant x _ (q t) kappa (m t) hx (hq t)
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
  have hlow : (∑ i,p i*L (x i))≤C := by
    calc
      _ = ∑ t,w t*(∑ i,q t i*L (x i)) := by
        simp only [mul_sum,←hm]
        rw [sum_comm]
        simp only [sum_mul,mul_assoc]
      _ ≤ C := by
        exact sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (sub_nonneg.mp (hCell t)) (hw t))
  exact actual_late_scalar_4 x p C hx hp hfloor ha ha1 hroot hSlope.le hlow

end FranklV22ShiftCommonLate
#print axioms FranklV22ShiftCommonLate.actual_late_scalar_common
