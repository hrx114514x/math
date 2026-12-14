import Suite.FranklV22YZLateOuterNumeratorBridge
import Suite.FranklV22YZLateOuterNumeratorBoxes

namespace FranklV22YZLateOuterNumerator
open Real Set Filter
open scoped Topology
open FranklV22YZEarlyRawTransfer (sourceT)

theorem offset_allowance_difference {m : ℝ} (G : m∈Ioo (0:ℝ) 1) (a b : ℚ) :
    offset b m=offset a m+((a:ℝ)-(b:ℝ))/sourceT := by
  rw [physical_offset_exact G.1 G.2,physical_offset_exact G.1 G.2]
  unfold physicalOffset
  ring

theorem allowance_offsets_same_derivative {m d : ℝ} (G : m∈Ioo (0:ℝ) 1) (a b : ℚ)
    (HD : HasDerivAt (offset a) d m) : HasDerivAt (offset b) d m := by
  apply (HD.add_const (((a:ℝ)-(b:ℝ))/sourceT)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds G.1 G.2] with u hu
  exact offset_allowance_difference hu a b

theorem original_allowance_shift_136 {m q d : ℝ} (G : m∈Ioo (0:ℝ) 1)
    (HD : HasDerivAt (offset (0.001:ℚ)) d m)
    (H : 0.29524<beta*m*FranklV22YZEarlyTangent.A0 q+2*offset (0.001:ℚ) m-m*d) :
    HasDerivAt (normalizedTail (0.00136:ℚ) q)
        ((beta*m*FranklV22YZEarlyTangent.A0 q+2*offset (0.00136:ℚ) m-m*d)/m^3) m ∧
    0.29516<beta*m*FranklV22YZEarlyTangent.A0 q+2*offset (0.00136:ℚ) m-m*d := by
  refine ⟨normalized_tail_derivative _ _ G.1 (allowance_offsets_same_derivative G _ _ HD),?_⟩
  rw [offset_allowance_difference G (0.001:ℚ) (0.00136:ℚ)]
  norm_num [sourceT,Rat.cast_ofScientific] at *
  linarith only [H]

end FranklV22YZLateOuterNumerator
#print axioms FranklV22YZLateOuterNumerator.original_allowance_shift_136
