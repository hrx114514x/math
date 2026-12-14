import Suite.FKSSamplingOrdinaryFullCharge

namespace FKS

def samplingOrdinaryChargedTiny : Option (List (ℚ×List (Fin 2))×ℕ)×(ℕ×ℕ) :=
  let A := samplingExecOrdinaryCharged
    (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1)))
    (fun i=>if i=0 then 1/3 else 1/2) 2 [0]
  (A.1.map (fun x=>(x.1.map (fun a=>(a.1,a.2.sort (·≤·))),x.2)),A.2)

#eval samplingOrdinaryChargedTiny

end FKS
