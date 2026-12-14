import Suite.FKSGroupGainActivationAllPay
import Suite.FKSGroupGainReservedTwoMass
import Suite.FKSGroupGainGroupedReserved
import Suite.FKSRetainBudgetLocalPay

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]
variable {ed : E→Finset V} {label : E→C}

def RetainedStarCatalogue.gainReservedDeficit (B : RetainedStarCatalogue ed label)
    (x : E→ℝ) (c : C) : ℝ :=
  orderedPartCost ed x label c+gainOrderedPartReserve ed label (edgeMass ed x) c-
    (1-cliqueMass label (edgeMass ed x) c)/3

/-- Actual simultaneous payment over all named retained stars at the
true (possibly increased) marginal law. The selected link ranks may
depend on the entire second sample. -/
theorem RetainedStarCatalogue.gain_actual_reserved_star_pay
    (B : RetainedStarCatalogue ed label) (x : E→ℝ) (p : Finset E→ℝ)
    (rank : Finset E→E→ℕ) (hx : Feasible ed x) (hp : Law ed p)
    (hcl : CliquePartition ed label) (hmin : ∀ e,2≤(ed e).card)
    (hrank : ∀ t e,2≤rank t e) (hw : ∀ e,edgeMass ed x e≤marginal p e) :
    (∑ j : {c : C // c∈B.stars},B.gainReservedDeficit x j.1)≤
      (∑ t,p t*(∑ j : {c : C // c∈B.stars},if B.creditData.active t j.1 then
        B.unmaskedPayment j.1 j.2 x rank t else 0))+
      26*gainClipD ed Finset.univ (marginal p) (edgeMass ed x) := by
  classical
  let J := {c : C // c∈B.stars}
  let w := edgeMass ed x
  let G (j : J) := B.gainReservedDeficit x j.1
  let part (j : J) := Finset.univ.filter (fun e => label e=j.1)
  let clients (j : J) := (B.star j).two.image Subtype.val
  let avoid (j : J) := B.avoidingEdges j.1 j.2
  let center (j : J) := B.center j.1
  let pay (j : J) (t : Finset E) := B.unmaskedPayment j.1 j.2 x rank t
  have hpart : Set.PairwiseDisjoint (Set.univ : Set J) part := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro e hea heb
    exact hab (Subtype.ext ((Finset.mem_filter.mp hea).2.symm.trans (Finset.mem_filter.mp heb).2))
  have hC : ∀ j,clients j⊆part j := by
    intro j e h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.2⟩
  have hAv : ∀ j,avoid j⊆part j :=
    fun j e h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,B.avoiding_label j.1 j.2 e h⟩
  have hV : ∀ j e,e∈clients j→center j∈ed e := by
    intro j e h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    change B.center j.1∈ed f.1
    rw [RetainedStarCatalogue.center,dif_pos j.2]
    change (B.star j).center∈ed f.1
    rw [← ((B.star j).two_form f hf).2]
    simp
  have hW (e : E) : 0≤w e ∧ w e≤marginal p e :=
    ⟨mul_nonneg (star_discount_nonneg ((by decide : 1≤2).trans (hmin e))) (hx.1 e),hw e⟩
  have hCap (j : J) := gain_high_center_clip_capacity ed Finset.univ (center j) x w hx
    (fun e _ => hmin e) (fun e _ => le_rfl)
  have hU (j : J) : (∑ e∈clients j,w e)≤1 := by
    have HE : clients j⊆gainCenterHigh ed Finset.univ (center j) :=
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV j e he⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg HE (fun e _ _ => (hW e).1)).trans
      ((hCap j).trans (by norm_num))
  have Hsub (j : J) : Feasible (fun e : {e : E // label e=j.1} => ed e.1) (fun e => x e.1) :=
    feasible_label_subtype ed x label j.1 hx
  have Hcl (j : J) (e f : {e : E // label e=j.1}) : (ed e.1∩ed f.1).Nonempty :=
    hcl e.1 f.1 (e.2.trans f.2.symm)
  have hP₀ (j : J) : 1/39≤1/3-(∑ e∈avoid j,w e) := by
    unfold avoid
    rw [B.avoiding_mass_equal]
    have H := (B.star j).avoiding_mass_le (fun e : {e : E // label e=j.1} => ed e.1)
      (fun e => x e.1) (Hsub j) (Hcl j)
    change (∑ e∈(B.star j).avoid,w e.1)≤4/13 at H
    linarith only [H]
  have HE (j : J) : gainReservedExcess (fun e : {e : E // label e=j.1} => ed e.1)
      (fun e => x e.1)=G j := by
    unfold gainReservedExcess G RetainedStarCatalogue.gainReservedDeficit
    rw [gain_reserved_cost_label_subtype,clique_mass_label_subtype]
  have HT (j : J) : (∑ e∈clients j,w e)=∑ e∈(B.star j).two,w e.1 := by
    unfold clients
    rw [Finset.sum_image]
    exact fun _ _ _ _ h => Subtype.ext h
  have HG (j : J) : G j≤(2/3)*(∑ e∈clients j,w e) := by
    have H := gain_reserved_excess_le_two_mass (fun e : {e : E // label e=j.1} => ed e.1)
      (fun e => x e.1) (Hsub j) (fun e => hmin e.1) (Hcl j)
    rw [HE] at H
    rw [HT]
    have K : Finset.univ.filter (fun e : {e : E // label e=j.1} => (ed e.1).card=2) =
        (B.star j).two := by
      ext e
      constructor
      · intro hh
        have hrank := (Finset.mem_filter.mp hh).2
        rcases Finset.mem_union.mp (show e∈(B.star j).two∪(B.star j).large∪(B.star j).avoid by
            rw [(B.star j).partition]; exact Finset.mem_univ _) with huv | hav
        · rcases Finset.mem_union.mp huv with ho | ho
          · exact ho
          · have h := ((B.star j).high_center e ho).1
            omega
        · have h := ((B.star j).high_avoid e hav).1
          omega
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((B.star j).two_form e h).1⟩
    rw [K] at H
    exact H
  have HQ (j : J) (t : Finset E) : 0≤pay j t ∧
      G j≤(1/3-(∑ e∈avoid j,w e))*pay j t := by
    have hD (hh : (B.double t j.1).isSome=true) : (B.star j).two.card=4 := by
      obtain ⟨g,hg⟩ := (B.double_iff t j.1).mp hh
      obtain ⟨_,h⟩ := hg.1
      exact h
    constructor
    · unfold pay RetainedStarCatalogue.unmaskedPayment
      apply add_nonneg
      · apply add_nonneg
        · exact Finset.sum_nonneg (fun e _ => mul_nonneg
            (rankCredit_nonneg ((by decide : 1≤2).trans (hrank t e.1))) (hW e.1).1)
        · split
          · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun e _ => (hW e.1).1))
          · exact le_rfl
      · exact (B.star j).localResidual_nonneg _ _
    · have H := (B.star j).gain_reserved_localResidual_pays (fun e => x e.1)
        (fun e => rank t e.1) (B.double t j.1).isSome (Hsub j) (Hcl j)
        (fun e _ => hrank t e.1) hD
      dsimp only at H
      change gainReservedExcess _ _≤_ at H
      rw [HE] at H
      unfold avoid
      rw [B.avoiding_mass_equal]
      exact H
  have H := gain_actual_activation_all_pay ed Finset.univ p hp w part clients avoid center G pay
    hpart hC hAv (fun _ => Finset.subset_univ _) (fun _ => Finset.subset_univ _) hV
    (fun e _ => hW e) hU hCap hP₀ HG (fun j t _ _ => HQ j t)
  apply H.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun v : ℝ => p t*v)
  apply Finset.sum_congr rfl
  intro j _
  exact if_congr ((B.active_iff_miss j.1 j.2 t).symm) rfl rfl

#print axioms RetainedStarCatalogue.gain_actual_reserved_star_pay
end
end FKS
