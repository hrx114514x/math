import Suite.FKSSamplingBasicRationalRecursiveGrid
import Suite.FKSSamplingExplicitFuel
import Suite.FKSSamplingPickNearPlane

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

def samplingContractPlaneExec {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (ed : E→Finset V) (S : Finset E) (e : E) : Finset (Option V) :=
  ((ed e\planeGround ed S).map someVertex) ∪
    if (planeGround ed S∩ed e).Nonempty then {none} else ∅

theorem sampling_contract_plane_exec_eq {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (ed : E→Finset V) (S : Finset E) (e : E) :
    samplingContractPlaneExec ed S e=contractPlaneEdge ed S e := by
  classical
  unfold samplingContractPlaneExec contractPlaneEdge planeTouches
  split_ifs <;> rfl

/-- Actual basic-run executable program, with one recursive call
per contracted plane. Fuel is the number of labels plus one.
The two local parameters are computable rational functions of n. -/
def samplingExecBasic (n : ℕ) :
    ∀ (F : ℕ) (V E : Type) [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E],
      (E→Finset V)→(E→ℚ)→Option (List (SamplingAtom E))
  | 0,_,_,_,_,_,_,_,_ => none
  | F+1,V,E,_,_,_,_,ed,q =>
    let y (e : E) := rationalDiscount (ed e).card*q e
    match samplingPickNearPlane ed q n with
    | none =>
      if H : (Finset.univ : Finset E).Nonempty then
        some (samplingDeterministicReducedOutput ed y n (samplingExplicitBitCap n)
          (samplingExplicitFuel n) ((Finset.univ : Finset E).min' H))
      else some [(1,∅)]
    | some S =>
      let X := {e : E // e∉S}
      let ed' (e : X) := samplingContractPlaneExec ed S e.val
      let q' (e : X) := q e.val
      (samplingExecBasic n F (Option V) X ed' q').map (samplingRestoreContractedList ed S y)

#print axioms sampling_contract_plane_exec_eq
end FKS
