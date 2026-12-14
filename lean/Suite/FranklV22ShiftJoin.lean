import Suite.FranklV22ShiftJoinNumbers
import Suite.FranklV22ShiftKernelTail
import Mathlib.Topology.Order.IntermediateValue

namespace FranklV22ShiftJoin
open Real Set FranklV22ShiftKernelJensen FranklV22ShiftKernelTail
open FranklV22ShiftJoinNumbers

/-- The larger SHIFT branch join exists, lies strictly inside the unit
interval, and has strictly negative derivative of the actual kernel. -/
theorem exists_join :
    ∃ a : ℝ, 0<a ∧ a<1 ∧ (0.4:ℝ)<a*a ∧
      kfun kappa (a*a)=0.38 ∧ K' kappa (a*a)<0 := by
  have h₁ : kfun kappa 1 < (0.38:ℝ) := by
    unfold kfun FranklV22ShiftEntropyConcave.h
    simp
    linarith only [kappa_enclosure.1]
  have hmem : (0.38:ℝ)∈Icc (kfun kappa 1) (kfun kappa 0.4) :=
    ⟨h₁.le,join_kernel_gt.le⟩
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (by norm_num : (0.4:ℝ)≤1)
    (K_continuous kappa).continuousOn hmem
  have hlo : (0.4:ℝ)<z := lt_of_le_of_ne hz.1 (by intro hh; rw [←hh] at he; linarith only [he,join_kernel_gt])
  have hhi : z<1 := lt_of_le_of_ne hz.2 (by intro hh; rw [hh] at he; linarith only [he,h₁])
  have hz0 : 0<z := by linarith
  refine ⟨sqrt z, sqrt_pos_of_pos hz0,?_ ,?_ ,?_ ,?_⟩
  · have hs := sq_sqrt hz0.le
    by_contra hh
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh)) (sqrt_nonneg z)
    nlinarith
  all_goals rw [←pow_two,sq_sqrt hz0.le]
  · exact hlo
  · exact he
  · exact lt_of_le_of_lt (K'_antitone kappa ⟨by norm_num,by norm_num⟩ ⟨hz0,hhi⟩ hlo.le) join_slope_negative

end FranklV22ShiftJoin
#print axioms FranklV22ShiftJoin.exists_join
