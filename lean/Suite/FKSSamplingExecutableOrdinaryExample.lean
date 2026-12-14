import Suite.FKSSamplingExecutableOrdinary

namespace FKS
open LeanSuite.SamplingThinning

/-- One-vertex input with two singleton labels sharing that vertex.
Tests exact outer execution and deterministic singleton prefix restoration
without running a reduced sampler at paper-scale parameters. -/
def samplingOrdinarySingletonTiny : Option (List (ℚ×List (Fin 2))) :=
  (samplingExecOrdinary (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1)))
    (fun i=>if i=0 then 1/3 else 1/2) 2 [0]).map
    (fun L => (L.filter (fun a=>0<a.1)).map (fun a=>(a.1,a.2.sort (·≤·))))

#eval samplingOrdinarySingletonTiny

end FKS
