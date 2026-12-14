import Suite.FranklV10ShiftAssembly
import Mathlib.Tactic.FinCases

namespace FranklV10ShiftMesh
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def mesh (i : ℕ) : ℚ := (i:ℚ)^2/((i:ℚ)^2+(68-(i:ℚ))^2)

def meshError (i : ℕ) : ℚ :=
  if i=0 ∨ i=67 then
    let d := mesh (i+1)-mesh i
    d/2+d^2/(8*(1-d))
  else
    let a := mesh i
    let b := mesh (i+1)
    (b-a)^2/(8*min (a*(1-a)) (b*(1-b)))

/-- Exact rational mesh geometry for all adjacent-node intervals of SHIFT §4.
Analytic interpolation bounds and the entropy-kernel vertex certificate
are separate from this calculation. -/
theorem all_mesh_intervals (i : Fin 68) :
    mesh i < mesh (i+1) ∧ meshError i ≤ (45:ℚ)/100000 := by
  fin_cases i <;> norm_num [meshError,mesh,min_def]

theorem mesh_endpoints : mesh 0=0 ∧ mesh 68=1 := by norm_num [mesh]
end FranklV10ShiftMesh
#print axioms FranklV10ShiftMesh.all_mesh_intervals
