import Suite.FKSGroupGainSampleAggregate
import Suite.FKSGroupGainIndexedAdaptiveLedger
import Suite.FKSGroupGainCatalogueLift
import Suite.FKSGroupGainIndexedOneSide

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E I₀ : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [Fintype I₀]

/-- Complete clipped lower comparison for a fixed actual partition:
temporary deletion/exceptional outcomes and all external credits
can depend on the entire original outcome, not just its high part. -/
theorem gain_clipped_indexed_adaptive_partition_comparison
    (ed : E→Finset V) (label : E→E⊕E) (x : E→ℝ) (s : Finset E)
    (v₀ : V) (R : E→Prop) [DecidablePred R] (sample : I₀→Finset E) (p : I₀→ℝ)
    (keep : I₀→E→Prop) (exceptional : I₀→Bool) (cover : I₀→E→E)
    (hmin : ∀ e,2≤(ed e).card) (hx : Feasible ed x) (hp : ∀ i,0≤p i)
    (hq : Law ed (pushWeights sample p)) (hmatch : ∀ i,0<p i→Matching ed (sample i))
    (hw : ∀ e,edgeMass ed x e≤marginal (pushWeights sample p) e)
    (hl : ∀ e,R e→∃ f∈s,label e=Sum.inl f)
    (hs : ∀ e,¬R e→label e=Sum.inr e)
    (hcl : CliquePartition ed label) (hi : Function.Injective ed)
    (hCover : ∀ t,0<p t→∀ e,
      let B := gainReservedCatalogue ed label x s v₀ hx hcl hmin hi
      B.isLeaf e→keep t e→B.creditData.active (sample t) (label e)→
        cover t e∈sample t ∧ B.leaf e∈ed (cover t e)) :
    let B := gainReservedCatalogue ed label x s v₀ hx hcl hmin hi
    let w := edgeMass ed x
    budgetSurplus ed x+gainTotalStaticReserve ed w≤
      ((s.card:ℝ)-(∑ e,w e))/3+
        (∑ t,p t*((∑ e∈sample t,gainRobustOrdinary ed R e)+
          B.gainIndexedAdaptiveRemainder x sample keep exceptional cover t))+
        29*gainClipD ed Finset.univ (marginal (pushWeights sample p)) w := by
  classical
  dsimp only
  let B := gainReservedCatalogue ed label x s v₀ hx hcl hmin hi
  let w := edgeMass ed x
  let D := gainClipD ed Finset.univ (marginal (pushWeights sample p)) w
  let r (t : I₀) := (B.gainFilteredCreditData (keep t)).rankEvent (sample t)
  let d (t : I₀) := (B.gainFilteredCreditData (keep t)).intersectionEvent (sample t)
  have HS := gain_reservedCatalogue_pays_all_parts ed label x s v₀ hx hcl hmin hi
  dsimp only at HS
  have HP := B.gain_indexed_adaptive_catalogue_ledger x sample p keep exceptional cover
    hx hp hq hmatch hcl hmin hi hw hCover
  dsimp only at HP
  have HL := HS.trans HP
  have HE := gain_clipped_indexed_one_orientation ed label x s R sample p
    r d (B.gainIndexedAdaptiveRemainder x sample keep exceptional cover) (26*D)
    hmin hx hp hw hl hs hcl
    (fun t e f h => (B.gainFilteredCreditData (keep t)).rank_payable (sample t) e f h)
    (fun t e f h => (B.gainFilteredCreditData (keep t)).intersection_payable hcl (sample t) e f h) (by
      dsimp only
      apply le_trans _ HL
      exact Finset.sum_le_sum (fun f _ => by unfold RetainedStarCatalogue.gainReservedDeficit; linarith))
  dsimp only at HE
  change _≤_+29*D
  change _≤_+26*D+3*D at HE
  unfold gainTotalStaticReserve
  dsimp only [B] at HE
  linarith only [HE]

#print axioms gain_clipped_indexed_adaptive_partition_comparison
end
end FKS
