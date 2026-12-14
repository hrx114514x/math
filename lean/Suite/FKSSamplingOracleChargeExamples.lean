import Suite.FKSSamplingOracleCandidateCharge
import Suite.FKSSamplingThinFillPrimitivesCharge

namespace FKS
open LeanSuite.SamplingThinning

/-- Two tagged overlapping labels test real candidate generation on a tiny list. -/
def samplingOracleTinyCharge : ℕ×ℕ×ℕ :=
  let ed (_ : Fin 2) : Finset (Fin 1) := {0}
  let h (e : Fin 2) : ℚ := if e=0 then 1 else 1/2
  let L : List (SamplingAtom (Fin 2)) := [(1/2,{0}),(1/2,{1})]
  let C := samplingExecutableOracleCharged ed h L
  (C.moves.card,C.ratOps,C.conflictChecks)

/-- Exact observed split; no large manuscript iteration constants used. -/
def samplingThinTinyCharge : List (ℚ×List (Fin 2))×ℕ×List ℚ :=
  let L : List (SamplingAtom (Fin 2)) := [(3/4,{0}),(1/4,∅)]
  let S := samplingThinCharged 0 L (1/2)
  (S.value.map (fun a=>(a.1,a.2.sort (·≤·))),S.ratOps,S.amounts)

#eval samplingOracleTinyCharge
#eval samplingThinTinyCharge

end FKS
