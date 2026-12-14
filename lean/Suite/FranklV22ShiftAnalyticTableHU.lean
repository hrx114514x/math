import Suite.FranklV22ShiftRatEntropy
import Suite.FranklV22ShiftMeshTables

namespace FranklV22ShiftAnalyticTableHU
open FranklV22ShiftRatEntropy FranklV22ShiftMeshTables FranklV10ShiftMesh
open FranklV22ShiftEntropyConcave

/-- One exact check of every upper entropy mesh entry, against formally
justified rational odd-log-series tail envelopes. -/
theorem H_checked : (List.range 69).all (fun i =>
    decide (valid (mesh i) ∧ Hhi (mesh i)≤H i))=true := by native_decide

/-- One exact check of every product-kernel lower table entry (69²). -/
theorem U_checked : (List.range 69).all (fun i => (List.range 69).all (fun j =>
    decide (valid (mesh i*mesh j) ∧ U i j≤Hlo (mesh i*mesh j))))=true := by native_decide

theorem actual_H {i : ℕ} (hi : i<69) : h (mesh i : ℝ)≤(H i:ℝ) := by
  have hh := of_decide_eq_true (List.all_eq_true.mp H_checked i (List.mem_range.mpr hi))
  exact (bounded_h _ hh.1).2.trans (Rat.cast_le.mpr hh.2)

theorem actual_U {i j : ℕ} (hi : i<69) (hj : j<69) :
    (U i j:ℝ)≤h ((mesh i : ℝ)*(mesh j : ℝ)) := by
  have hh := List.all_eq_true.mp U_checked i (List.mem_range.mpr hi)
  have hg := of_decide_eq_true (List.all_eq_true.mp hh j (List.mem_range.mpr hj))
  have he := (Rat.cast_le.mpr hg.2).trans (bounded_h _ hg.1).1
  simpa only [Rat.cast_mul] using he

end FranklV22ShiftAnalyticTableHU
#print axioms FranklV22ShiftAnalyticTableHU.actual_H
#print axioms FranklV22ShiftAnalyticTableHU.actual_U
