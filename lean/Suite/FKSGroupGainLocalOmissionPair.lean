import Suite.FKSGroupGainOmissionPair
import Suite.FKSGroupGainLocalOmissionPoint

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_omission_nonexceptional_pair_bound_local
    (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ ε : ℝ)
    (bad : Finset (Finset E)) (s t : Finset E)
    (hne : ∀ e,(ed e).Nonempty) (hh : ∀ e,0≤h e)
    (hδ : 0<δ) (hε : ε≤δ)
    (hs : Matching ed s) (ht : Matching ed t)
    (hS : GainLocalInsertBound ed h H s ε)
    (hT : GainLocalInsertBound ed h H t ε)
    (hsGood : s∉bad) (hHigh : ∀ e∈H,ε+6*δ<h e) :
    (gainOmittedCount H (gainDeclaredPartners ed h H δ bad) s t:ℝ)≤
      (gainNonIsolatedLinks ed H s t:ℝ)+gainLowPair ed h H δ s t+gainLowPair ed h H δ t s := by
  classical
  let O := H\gainCovered H (gainDeclaredPartners ed h H δ bad) s
  have HE : (gainOmittedCount H (gainDeclaredPartners ed h H δ bad) s t:ℝ)=
      ∑ e∈t∩H,if e∈O then (1:ℝ) else 0 := by
    unfold gainOmittedCount
    rw [Finset.sum_boole]
  have HS := Finset.sum_le_sum (s:=t∩H) (fun e he =>
    gain_pointwise_omission_charge_local ed h H δ ε bad s t e hne hh hδ hε hs ht hS hT hsGood he
      (hHigh e (Finset.mem_inter.mp he).2))
  simp only [Finset.sum_add_distrib] at HS
  have HC : (gainNonIsolatedLinks ed H s t:ℝ)=∑ e∈t∩H,(gainBadDegree ed H s t e:ℝ) := by
    unfold gainNonIsolatedLinks gainBadDegree
    rw [Nat.cast_sum]
  have HR := gain_isolated_reverse_cost_le ed h H s t δ hδ hh
  rw [HE,HC]
  apply HS.trans
  exact add_le_add_left HR _

#print axioms gain_omission_nonexceptional_pair_bound_local
end
end FKS
