import Suite.FKSSamplingCapacityCloneCharge
import Suite.FKSSamplingCapacitySortCharge
import Suite.FKSSamplingCapacityCutCharge

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5000000
variable {m : ℕ} {V : Type} [Fintype V] [LinearOrder V]

def capGridSortedEligibleCharged (x : Fin m→ℕ) (S : Finset (Fin m)) :
    List (Fin m)×ℕ :=
  capGridSortCharged (fun e f=>decide (x f≤x e))
    ((List.finRange m).filter (fun e=>decide (e∈S)))

theorem cap_grid_sorted_eligible_charged (x : Fin m→ℕ) (S : Finset (Fin m)) :
    (capGridSortedEligibleCharged x S).1=capGridSortedEligible x S ∧
    (capGridSortedEligibleCharged x S).2≤m^2 := by
  have H := cap_grid_sort_charged (fun e f : Fin m=>decide (x f≤x e))
    ((List.finRange m).filter (fun e=>decide (e∈S)))
  have hl : ((List.finRange m).filter (fun e=>decide (e∈S))).length≤m := by
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange m)
  exact ⟨H.1,H.2.trans (Nat.pow_le_pow_left hl _)⟩

def capGridAnchorSiteOrderCharge (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (x : Fin m→ℕ) : ℕ :=
  let a := fun e=>capGridChooseEligible (ed e) (h e) 0
  let b := fun e=>capGridChooseEligible (ed e) (h e) 1
  ∑ v : V,(capGridSortedEligibleCharged x (capGridEligibleSite a b v)).2

def capGridAnchorHeadOrderCharge (x : Fin m→ℕ) (a : Fin m→V) : ℕ :=
  ∑ v : V,(capGridSortedEligibleCharged x (capGridDesignated a v)).2

theorem cap_grid_anchor_site_order_charge (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (x : Fin m→ℕ) : capGridAnchorSiteOrderCharge ed h x≤Fintype.card V*m^2 := by
  unfold capGridAnchorSiteOrderCharge
  calc
    _ ≤ ∑ _ : V,m^2 := Finset.sum_le_sum (fun v _=>(cap_grid_sorted_eligible_charged x _).2)
    _ = _ := by simp [nsmul_eq_mul]

theorem cap_grid_anchor_head_order_charge (x : Fin m→ℕ) (a : Fin m→V) :
    capGridAnchorHeadOrderCharge x a≤Fintype.card V*m^2 := by
  unfold capGridAnchorHeadOrderCharge
  calc
    _ ≤ ∑ _ : V,m^2 := Finset.sum_le_sum (fun v _=>(cap_grid_sorted_eligible_charged x _).2)
    _ = _ := by simp [nsmul_eq_mul]

def capGridCloneOverheadEnvelope (V : Type) [Fintype V] (m : ℕ) : ℕ :=
  let k := Fintype.card V
  2*(k*m^2)+m*(k*(2*m+m*(2*m+1))+(k*m)*(2*(k*m)+2))

def capGridCloneOverhead (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D) : ℕ :=
  capGridAnchorSiteOrderCharge ed h x+
    match capGridActualCertifiedFront ed h D hD x hx with
    | none => 0
    | some B => capGridAnchorHeadOrderCharge x B.anchor+B.toGridSlots.cutScalarCharge

theorem cap_grid_clone_overhead_bound
    (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D)
    (cap : V→ℕ) (hcap : ∀ v, capGridVertexMass ed x v≤cap v*D) :
    capGridCloneOverhead ed h D hD x hx≤capGridCloneOverheadEnvelope V m := by
  obtain ⟨B,hB,_,_,_,hm⟩ := cap_grid_actual_certified_front_correct ed h D hD x hx cap hcap
  have H := cap_grid_anchor_site_order_charge ed h x
  have H' := cap_grid_anchor_head_order_charge x B.anchor
  have H'' := B.toGridSlots.cut_scalar_charge_polynomial hm
  unfold capGridCloneOverhead capGridCloneOverheadEnvelope
  rw [hB]
  dsimp only
  change capGridAnchorSiteOrderCharge ed h x+
    (capGridAnchorHeadOrderCharge x B.anchor+B.toGridSlots.cutScalarCharge)≤_
  omega

#print axioms cap_grid_clone_overhead_bound
end FKS
