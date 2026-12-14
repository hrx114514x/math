import Suite.FranklV22ShiftMeshTables

namespace FranklV22ShiftMeshReplay
open FranklV10ShiftMesh FranklV22ShiftMeshTables

def s : ℚ := 0.6112
def eps : ℚ := 0.00045
def floorE : ℚ := 0.295-eps
def gamma : ℚ := 2*s-1
def theta : ℚ := (1/2-s*s)/(s-s*s)-0.014

def score (P : List (Nat×ℚ)) : ℚ :=
  let bv := (P.map fun (i,w) => w*V i).sum
  let he := eps+(P.map fun (i,w) => w*H i).sum
  let uv := (P.map fun (i,w) => (P.map fun (j,v) => w*v*U i j).sum).sum
  (-theta)*(1+0.1)*0.0074+gamma*R+(1-theta)*((1+0.1)*uv+gamma*bv-(1+0.1+gamma)*he)

def bracket (i j : Nat) : Bool := decide (i<j ∧ mesh i<s ∧ s<mesh j)

def pairTest (i j : Nat) : Bool :=
  if bracket i j then
    let a := (mesh j-s)/(mesh j-mesh i)
    let b := 1-a
    if floorE≤a*H i+b*H j then decide ((-0.003596:ℚ)<score [(i,a),(j,b)]) else true
  else true

def triangleTest (i j k : Nat) : Bool :=
  if bracket i j && decide (i<k ∧ k<j) then
    let a := (mesh j-s)/(mesh j-mesh i)
    let b := 1-a
    let ent := a*H i+b*H j
    if ent<floorE then
      let p := (mesh j-mesh k)/(mesh j-mesh i)
      let q := 1-p
      let gap := H k-p*H i-q*H j
      if gap≤0 then false
      else
        let c := (floorE-ent)/gap
        let a' := a-p*c
        let b' := b-q*c
        if 0≤a' ∧ 0≤b' then decide ((-0.003528:ℚ)<score [(i,a'),(k,c),(j,b')]) else true
    else true
  else true

def grid := List.range 69

def full_check : Bool :=
  grid.all (fun i => grid.all (fun j =>
    pairTest i j && grid.all (fun k => triangleTest i j k)))

/-- Exact mechanized replay on the frozen rational table. Correct
enclosure of every table entry for the analytic kernels is separate. -/
theorem full_check_passed : full_check = true := by native_decide

end FranklV22ShiftMeshReplay
#print axioms FranklV22ShiftMeshReplay.full_check_passed
