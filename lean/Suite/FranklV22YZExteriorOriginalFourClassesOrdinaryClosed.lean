import Suite.FranklV22YZExteriorOriginalFourClasses
import Suite.FranklV22YZS7OriginalVerified

namespace FranklV22YZExteriorOriginalFourClasses
open Real Set Finset
open scoped BigOperators

theorem actual_exterior_count_sum_without_ordinary_debit_premise
    {I C J : Type*} [Fintype I] [Fintype C] [DecidableEq C] [Fintype J]
    (Z : J→Site I C) (k : J→Tier) (T : ℝ) (hT : 9.55≤T)
    (hw : ∀ j i,0≤(Z j).w i) (hW : ∀ j,∑ i,(Z j).w i=1)
    (hx : ∀ j i,(Z j).x i∈Icc (0:ℝ) 1) (hm : ∀ j,0.61120≤avg (Z j))
    (hk : ∀ j,category (k j) (Z j))
    (hFirst : ∀ j,k j=.first→dt (Z j)≤0.192*gat (Z j)) :
      0.0000040593*(((univ : Finset J).filter (fun i=>k i=.ordinaryLow)).card:ℝ)+
      0.00001237*(((univ : Finset J).filter (fun i=>k i=.featureLow)).card:ℝ)+
      0.00397453*(∑ i∈(univ : Finset J).filter (fun i=>k i=.ordinaryHigh ∨ k i=.featureHigh),gat (Z i))
      ≤∑ i,paid T (Z i) := by
  apply actual_exterior_original_count_sum Z k T hT hw hW hx hm hk hFirst
  intro j E
  have H := hk j
  rw [E] at H
  change 0.61230≤avg (Z j) ∧ ent (Z j)∈Icc (0.09:ℝ) 0.295 at H
  exact FranklV22YZS7OriginalVerified.actual_original_s7_debit (Z j).w (Z j).x (Z j).tr
    (hw j) (hW j) (hx j) ((by norm_num : (0.61135:ℝ)≤0.61230).trans H.1) H.2.2

end FranklV22YZExteriorOriginalFourClasses
#print axioms FranklV22YZExteriorOriginalFourClasses.actual_exterior_count_sum_without_ordinary_debit_premise
