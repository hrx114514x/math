import Suite.FKSSamplingExecutableActualDecomposition

namespace FKS
/-- A one-vertex two-label exact rational instance:
[1/3,2/3] is extracted as 2/3 of [0,1] and 1/3 of [1,0]. -/
def samplingDecompositionTinyRun : Option (List ((ℚ×ℚ)×ℚ)) :=
  (samplingExecFractionalDecompose (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1)))
    [0,1] [0] (fun i => if i=0 then 1/3 else 2/3)).map
      (fun L => L.map (fun a => ((a.1 0,a.1 1),a.2)))

#eval samplingDecompositionTinyRun

end FKS
