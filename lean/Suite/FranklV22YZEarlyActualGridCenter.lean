import Suite.FranklV22YZEarlyActualCenter

namespace FranklV22YZEarlyActualGridCenter
open FranklV22YZIntervals

def centeredGridScale : ℚ := 2^104
def decode (a : ℤ) : ℚ := (a:ℚ)/centeredGridScale
def gridCell (a b : ℤ) : QInterval := ⟨decode a,decode b⟩
def flooredCenter (a b : ℤ) : ℚ := decode ((a+b)/2)

theorem centered_floor_grid_is_in_cell (a b : ℤ) (h : a≤b) :
    Holds (gridCell a b) (flooredCenter a b : ℝ) := by
  have H : a≤(a+b)/2 ∧ (a+b)/2≤b := by omega
  have S : 0<centeredGridScale := by unfold centeredGridScale; positivity
  refine ⟨Rat.cast_le.mpr ?_,Rat.cast_le.mpr ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast H.1) S.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast H.2) S.le

end FranklV22YZEarlyActualGridCenter

#print axioms FranklV22YZEarlyActualGridCenter.centered_floor_grid_is_in_cell
