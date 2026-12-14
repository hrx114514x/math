import Suite.FKSSamplingGaussianCached
import Suite.FKSSamplingGaussianCachedWalkCharge

namespace FKS
/-- Exact cached, materialized Gaussian on [[1,1,0],[0,1,1]]. -/
def samplingGaussianCachedTiny : Option (List ℚ)×ℕ :=
  let keys : List (Fin 3) := [0,1,2]
  let R : List (Fin 3→ℚ) := [fun e=>if e=2 then 0 else 1,fun e=>if e=0 then 0 else 1]
  let S := samplingExecNullCached keys keys R
  (S.1.map (fun d=>keys.map d),S.2)

#eval samplingGaussianCachedTiny

end FKS
