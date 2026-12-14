import Suite.FKSSamplingExecutableCompression

namespace FKS

/-- Four atoms on two labels compress to a smaller law without altering
either marginal. Kept small for an actual exact runtime smoke test. -/
def samplingCompressionTiny : Option (List (ℚ×List (Fin 2))×ℕ) :=
  (samplingExecCompress [0,1] 5
    ([(1/4,∅),(1/4,{0}),(1/4,{1}),(1/4,{0,1})] : List (SamplingAtom (Fin 2)))).map
      (fun a=>(a.1.map (fun b=>(b.1,b.2.sort (·≤·))),a.2))

#eval samplingCompressionTiny

end FKS
