import Suite.FranklV22YZExteriorOriginalFourClassesOrdinaryClosed
import Suite.FranklV22YZExteriorFirstTier192Closed

namespace FranklV22YZExteriorOriginalFourClasses
open Set Finset
open scoped BigOperators

theorem actual_exterior_count_sum_without_debit_premises
    {I C J : Type*} [Fintype I] [Fintype C] [DecidableEq C] [Fintype J]
    (Z : J→Site I C) (k : J→Tier) (T : ℝ) (hT : 9.55≤T)
    (hw : ∀ j i,0≤(Z j).w i) (hW : ∀ j,∑ i,(Z j).w i=1)
    (hx : ∀ j i,(Z j).x i∈Icc (0:ℝ) 1) (hm : ∀ j,0.61120≤avg (Z j))
    (hk : ∀ j,category (k j) (Z j)) :
      0.0000040593*(((univ : Finset J).filter (fun i=>k i=.ordinaryLow)).card:ℝ)+
      0.00001237*(((univ : Finset J).filter (fun i=>k i=.featureLow)).card:ℝ)+
      0.00397453*(∑ i∈(univ : Finset J).filter (fun i=>k i=.ordinaryHigh ∨ k i=.featureHigh),gat (Z i))
      ≤∑ i,paid T (Z i) := by
  apply actual_exterior_count_sum_without_ordinary_debit_premise Z k T hT hw hW hx hm hk
  intro j E
  have H := hk j
  rw [E] at H
  exact FranklV22YZExteriorFirstTier192.actual_first_tier_debit (Z j).w (Z j).x (Z j).tr
    (hw j) (hW j) (hx j) ((by norm_num : (0.6112 : ℝ) ≤ 0.61120).trans (hm j)) H

end FranklV22YZExteriorOriginalFourClasses
#print axioms FranklV22YZExteriorOriginalFourClasses.actual_exterior_count_sum_without_debit_premises
