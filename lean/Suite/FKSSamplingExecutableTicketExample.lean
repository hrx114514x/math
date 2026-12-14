import Suite.FKSSamplingExecutableTicketBridge

namespace FKS

/-- At the three interval boundaries and at the first rejected code,
check the actual end-to-end compressed reader on a tiny instance. -/
def samplingTicketTinyRun : Option (ℕ×List (Option (List (Fin 2)))) :=
  (samplingExecOrdinaryCompressed (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1)))
    (fun i=>if i=0 then 1/3 else 1/2) 2 [0]).map (fun a =>
      (samplingTicketSize a.1,[0,12,30,36].map (fun r=>
        (samplingReadTicket a.1 r).map (fun s=>s.sort (·≤·)))))

#eval samplingTicketTinyRun

end FKS
