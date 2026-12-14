import Suite.FKSGroupGainIndexedOneSide
import Suite.FKSGroupGainSampleAggregate

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E I : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [Fintype I]

/-- If the first original draw is exceptional, make every high label
a singleton and quote only its real unretained ordinary charge.
There is no spurious active-star or external-credit payment. -/
theorem gain_indexed_exceptional_first_partition
    (ed : E→Finset V) (x : E→ℝ) (s : Finset E) (sample : I→Finset E) (p : I→ℝ)
    (hmin : ∀ e,2≤(ed e).card) (hx : Feasible ed x) (hp : ∀ i,0≤p i)
    (hw : ∀ e,edgeMass ed x e≤marginal (pushWeights sample p) e) :
    let w := edgeMass ed x
    budgetSurplus ed x+gainTotalStaticReserve ed w≤
      ((s.card:ℝ)-(∑ e,w e))/3+
        (∑ t,p t*(∑ e∈sample t,(1/3+linearSurcharge ed e)))+
        3*gainClipD ed Finset.univ (marginal (pushWeights sample p)) w := by
  classical
  dsimp only
  let label (e : E) : E⊕E := Sum.inr e
  have Hcl : CliquePartition ed label := by
    intro e f h
    have heq := Sum.inr.inj h
    subst f
    simp only [Finset.inter_self]
    apply Finset.card_pos.mp
    have H := hmin e
    omega
  have Hlocal (e : E) :
      orderedPartCost ed x label (Sum.inl e)-
        (1-cliqueMass label (edgeMass ed x) (Sum.inl e))/3+
        gainOrderedPartReserve ed label (edgeMass ed x) (Sum.inl e)≤0 := by
    have HK : ∀ f,label f≠Sum.inl e := fun _ => Sum.inr_ne_inl
    rw [orderedPartCost_empty ed x label _ HK]
    simp [cliqueMass,gainOrderedPartReserve,Finset.sum_filter,HK]
  have H := gain_clipped_indexed_one_orientation ed label x s (fun _ => False) sample p
    (fun _ _ _ => False) (fun _ _ _ => False) (fun _ => 0) 0
    hmin hx hp hw (fun _ h => h.elim) (fun _ _ => rfl) Hcl
    (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) (by
      dsimp only
      simpa using Finset.sum_nonpos (s := s) (fun e _ => Hlocal e))
  simpa [gainTotalStaticReserve,gainRobustOrdinary] using H

#print axioms gain_indexed_exceptional_first_partition
end
end FKS
