import Suite.FKSGroupGainReservedClassify
import Suite.FKSGroupGainLocalAdaptive
import Suite.FKSGroupGainReserveSubtype
import Suite.FKSGroupGainStarRestriction

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_reserved_cut_exact (ed : E→Finset V) (x : E→ℝ) (drop : Finset E) :
    gainReservedExcess ed (fun e => if e∈drop then 0 else x e) =
      gainReservedExcess (fun e : {e : E // e∉drop} => ed e.1) (fun e => x e.1) := by
  classical
  let x' (e : E) := if e∈drop then 0 else x e
  let label (e : E) := decide (e∉drop)
  let k := true
  have H (e : E) : (e∉drop) = (label e=k) := by simp [label,k]
  let sub : {e : E // e∉drop} ≃ {e : E // label e=k} :=
    Equiv.subtypeEquivRight (fun e => iff_of_eq (H e))
  have Hm (f : E→ℝ) : (∑ e : {e : E // e∉drop},f e.1)=
      ∑ e : {e : E // label e=k},f e.1 := by
    apply Fintype.sum_equiv sub
    intro e
    rfl
  have Hp (f : E→E→ℝ) : (∑ e : {e : E // e∉drop},∑ g : {e : E // e∉drop},f e.1 g.1)=
      (∑ e : {e : E // label e=k},∑ g : {e : E // label e=k},f e.1 g.1) := by
    apply Fintype.sum_equiv sub
    intro e
    apply Fintype.sum_equiv sub
    intro f'
    rfl
  have Hcost : gainReservedCliqueCost (fun e : {e : E // e∉drop} => ed e.1) (fun e => x e.1) =
      gainReservedCliqueCost (fun e : {e : E // label e=k} => ed e.1) (fun e => x e.1) := by
    unfold gainReservedCliqueCost cliqueCost internalCost gainInternalReserve
    simp only [if_true]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (Hm (fun e => (((ed e).card : ℝ)*discount (ed e).card-1)*edgeMass ed x e))
        (Hp (fun e f => meetingTerm ed x e f-overlapTerm ed x e f)))
      (Hp (fun e f => (gainStaticRankReserve (ed e).card (ed f).card/2)*edgeMass ed x e*edgeMass ed x f))
  unfold gainReservedExcess
  change _-(1-(∑ e,edgeMass ed x' e))/3=_
  rw [Hcost]
  change _ = _-(1-(∑ e : {e : E // e∉drop},edgeMass ed x e.1))/3
  rw [Hm]
  have Hmass' := clique_mass_label_subtype ed x label k
  change (∑ e : {e : E // label e=k},edgeMass ed x e.1)=_ at Hmass'
  rw [Hmass',gain_reserved_cost_label_subtype]
  have HC : orderedPartCost ed x label k=cliqueCost ed x' := by
    unfold orderedPartCost linearSurcharge cliqueCost internalCost
    simp only [if_true]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      by_cases HE : e∈drop <;> simp [label,k,x',edgeMass,HE]
    · apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      by_cases HE : e∈drop <;> by_cases HF : f∈drop <;>
        simp [label,k,x',edgeMass,meetingTerm,overlapTerm,HE,HF]
  have HM : cliqueMass label (edgeMass ed x) k=∑ e,edgeMass ed x' e := by
    unfold cliqueMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases HE : e∈drop <;> simp [label,k,x',edgeMass,HE]
  have HR : gainOrderedPartReserve ed label (edgeMass ed x) k=gainInternalReserve ed x' := by
    unfold gainOrderedPartReserve gainInternalReserve
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    by_cases HE : e∈drop <;> by_cases HF : f∈drop
    all_goals simp [label,k,x',edgeMass,gainStaticPairTerm,HE,HF] <;> ring
  rw [HC,HM,HR]
  rfl

theorem gain_feasible_cut (ed : E→Finset V) (x : E→ℝ) (drop : Finset E)
    (hx : Feasible ed x) :
    Feasible (fun e : {e : E // e∉drop} => ed e.1) (fun e => x e.1) := by
  classical
  refine ⟨fun e => hx.1 e.1,fun v => ?_⟩
  simp only [Finset.sum_filter]
  have H : (∑ a : {e : E // e∉drop},if v∈ed a.1 then x a.1 else 0) =
      ∑ e∈(Finset.univ : Finset E).filter (fun e => e∉drop),if v∈ed e then x e else 0 :=
    (Finset.sum_subtype _ (by simp) (fun e => if v∈ed e then x e else 0)).symm
  rw [H,Finset.sum_filter]
  have H' := hx.2 v
  simp only [Finset.sum_filter] at H'
  apply le_trans _ H'
  apply Finset.sum_le_sum
  intro e _
  by_cases H : v∈ed e <;> by_cases H' : e∈drop <;> simp [H,H',hx.1 e]

#print axioms gain_reserved_cut_exact
#print axioms gain_feasible_cut
end
end FKS
