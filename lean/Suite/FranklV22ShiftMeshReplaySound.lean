import Suite.FranklV22ShiftMeshReplay

namespace FranklV22ShiftMeshReplaySound
open FranklV22ShiftMeshReplay FranklV22ShiftMeshTables FranklV10ShiftMesh

theorem pair_triangle_test {i j : Nat} (hi : i<69) (hj : j<69) :
    pairTest i j = true ∧ ∀ k<69, triangleTest i j k=true := by
  have h := List.all_eq_true.mp full_check_passed i (List.mem_range.mpr hi)
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have hhh : pairTest i j = true ∧ grid.all (fun k => triangleTest i j k) = true := by
    simpa using hh
  exact ⟨hhh.1,fun k hk => List.all_eq_true.mp hhh.2 k (List.mem_range.mpr hk)⟩

/-- Computed tables actually obey the strict chord-slope condition used
to skip triples whose outer pair is already above the entropy floor. -/
theorem chord_slopes_checked :
    (List.range 67).all (fun i => decide (
      (H (i+2)-H (i+1))/(mesh (i+2)-mesh (i+1)) <
      (H (i+1)-H i)/(mesh (i+1)-mesh i))) = true := by native_decide

theorem chord_slope {i : Nat} (hi : i<67) :
    (H (i+2)-H (i+1))/(mesh (i+2)-mesh (i+1)) <
    (H (i+1)-H i)/(mesh (i+1)-mesh i) := by
  exact of_decide_eq_true (List.all_eq_true.mp chord_slopes_checked i (List.mem_range.mpr hi))

theorem no_node_equal : (List.range 69).all (fun i => decide (mesh i≠s))=true := by native_decide

end FranklV22ShiftMeshReplaySound
#print axioms FranklV22ShiftMeshReplaySound.pair_triangle_test
#print axioms FranklV22ShiftMeshReplaySound.chord_slope
