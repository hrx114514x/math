import Suite.FKSSamplingSingletonPrefix
import Suite.FKSSamplingFillTraceWidth

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4400000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingRestoreSingletonCharged (ed : E→Finset V) (e : E) (q : E→ℚ)
    (L : List (SamplingAtom E)) : SamplingScalarTrace (List (SamplingAtom E)) :=
  let R := samplingSingletonBlocked ed e
  let base := L.filter (fun a=>¬Disjoint a.2 R)
  let free := L.filter (fun a=>Disjoint a.2 R)
  samplingFillPlaneRemainderCharged {e} q base free

theorem sampling_restore_singleton_charged_result (ed : E→Finset V) (e : E) (q : E→ℚ)
    (L : List (SamplingAtom E)) :
    (samplingRestoreSingletonCharged ed e q L).value=samplingRestoreSingleton ed e q L :=
  sampling_fill_plane_remainder_charged_result _ _ _ _

theorem sampling_restore_singleton_charged_budget (ed : E→Finset V) (e : E) (q : E→ℚ)
    (L : List (SamplingAtom E)) :
    (samplingRestoreSingletonCharged ed e q L).ratOps≤2*L.length+1 := by
  let R := samplingSingletonBlocked ed e
  let base := L.filter (fun a=>¬Disjoint a.2 R)
  let free := L.filter (fun a=>Disjoint a.2 R)
  have H := sampling_fill_plane_remainder_charged_budget {e} q base free
  have H' := (sampling_list_filter_partition L (fun a=>Disjoint a R)).2
  have Hsize : free.length+base.length=L.length := H'
  change (samplingFillPlaneRemainderCharged {e} q base free).ratOps≤_
  simp only [Finset.card_singleton,one_mul] at H
  omega

#print axioms sampling_restore_singleton_charged_result
#print axioms sampling_restore_singleton_charged_budget
end FKS
