import Suite.FKSSamplingCapacityExecSharp
import Suite.FKSSamplingCapacityOrdinaryCharge
import Suite.FKSSamplingCapacityAnchorCharge
import Suite.FKSSamplingCapacityFullFrontBudget
import Suite.FKSSamplingCapacityIncidenceCharge

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {m : ℕ} {V : Type} [Fintype V] [LinearOrder V]

def capGridInitialAnchorCharge (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (x : Fin m→ℕ) : ℕ :=
  let a := fun e=>capGridChooseEligible (ed e) (h e) 0
  let b := fun e=>capGridChooseEligible (ed e) (h e) 1
  let L := fun e=>capGridAnchorGroup x a b e (a e)
  let R := fun e=>capGridAnchorGroup x a b e (b e)
  (capGridAugmentSweepCharged (List.finRange m) L R (List.finRange m) (fun _=>none)).2

theorem cap_grid_initial_anchor_charge_bound (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (x : Fin m→ℕ) : capGridInitialAnchorCharge ed h x≤m*(2*m*(m+6)+2) := by
  unfold capGridInitialAnchorCharge
  simpa only [Fintype.card_fin,List.length_finRange] using
    cap_grid_sweep_charge_budget (List.finRange m) _ _ (List.finRange m) (fun _=>none)

def capGridResidentMergeVisits (ed : Fin m→Finset V) (D : ℕ) (x : Fin m→ℕ)
    (a : Fin m→V) : ℕ :=
  ∑ v : V, if 2≤capGridWholeSlots D (capGridVertexMass ed x v) then
    match capGridBestHead x (capGridDesignated a v) with
    | none => 0
    | some h =>
      let T := (capGridDesignated a v).erase h
      (capGridMergeRunCharged T x D T.card id).2
    else 0

theorem cap_grid_resident_merge_visits_bound (ed : Fin m→Finset V) (D : ℕ)
    (x : Fin m→ℕ) (a : Fin m→V) :
    capGridResidentMergeVisits ed D x a≤Fintype.card V*m^3 := by
  unfold capGridResidentMergeVisits
  calc
    _ ≤ ∑ _ : V,m^3 := by
      apply Finset.sum_le_sum
      intro v _
      split
      · split
        · omega
        · exact (cap_grid_pack_pair_budget _ x D).2
      · omega
    _ = _ := by simp [nsmul_eq_mul]

/-- The trace separates exact authored scalar/reduced-solver accounting
from unit queries (including pair-predicate tests). Sorting and finite
cache materialization are not implicitly charged in either field. -/
def capGridRunNonSingletonCharged (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D) :
    Option (List (SamplingAtom (Fin m)))×(ℕ×ℕ) :=
  let a := capGridInitialAnchorCharge ed h x
  match capGridActualCertifiedFront ed h D hD x hx with
  | none => (none,(a,0))
  | some B =>
    let A := B.toGridSlots
    letI := capGridPieceOrder A
    let C := capSamplingOrdinaryUncompressedCharged A.incidence A.weight
      (capGridSize V m) (capGridCloneVertices _)
    (C.1.map (capacityProjectedList Sigma.fst),
      (a+B.allSlotScalarCharge+A.incidenceScalarCharge+C.2.1,capGridResidentMergeVisits ed D x B.anchor+C.2.2))

theorem cap_grid_run_non_singleton_charged_result (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D) :
    (capGridRunNonSingletonCharged ed h D hD x hx).1=capGridRunNonSingleton ed h D hD x hx := by
  unfold capGridRunNonSingletonCharged capGridRunNonSingleton
  split
  · rename_i he
    simp [he]
  · rename_i B he
    simp only [he,Option.some_bind]
    simp only [CapacityGridSlotInput.execGridClone,cap_sampling_ordinary_uncompressed_charged_result]

theorem cap_grid_run_non_singleton_charged_bound
    (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D)
    (cap : V→ℕ) (hcap : ∀ v, capGridVertexMass ed x v≤cap v*D) :
    let n := capGridSize V m
    let S := (n+1)*(1+samplingExplicitFuel n+n+n*n)+n
    let T := capGridRunNonSingletonCharged ed h D hD x hx
    T.2.1≤m*(2*m*(m+6)+2)+Fintype.card V*m^2*(10*m+2*m*(5*m+3)+6)+
      (Fintype.card V*m^2)*(Fintype.card V*(4*m))+
      ((n+1)*((n+1)*(n*samplingGaussianLevelBudget (n+n) n n))+
        samplingDecomposeExtraEnvelope n (n+n)+(n+1)*samplingBasicRatEnvelope n+
        S+n*(2*S+1)) ∧
    T.2.2≤Fintype.card V*m^3+((n+1)*samplingBasicQueryEnvelope n (n+n)+n*n*(S+1)) := by
  intro n S T
  let cnt (v : V) := capGridSlotCount D (capGridVertexMass ed x v)
  obtain ⟨B,hB,hD',hx',hcap',hm⟩ := cap_grid_actual_certified_front_correct ed h D hD x hx cap hcap
  let A := B.toGridSlots
  letI := capGridPieceOrder A
  let verts := capGridCloneVertices cnt
  have hn : 2≤n := le_max_left _ _
  have hN : Fintype.card A.Piece≤n := by
    have H := A.exact_piece_polynomial (by simpa using hm)
    refine H.trans ?_
    unfold n capGridSize
    apply le_trans _ (le_max_right _ _)
    simp only [Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hR (e : Fin m) : (ed e).card≤n := by
    refine (Finset.card_le_univ _).trans ?_
    unfold n capGridSize
    apply le_trans _ (le_max_right _ _)
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hRanks (p : A.Piece) : 1≤(A.incidence p).card ∧ (A.incidence p).card≤n := by
    rw [A.incidence_rank]
    exact ⟨Finset.card_pos.mpr ⟨A.anchor p.1,A.anchor_mem p.1⟩,hR p.1⟩
  have hV : Fintype.card (CapacityClone cnt)≤n := by
    have H := CapacityGridSlotInput.exact_clone_vertex_polynomial (E:=Fin m) (cap:=cnt) (by simpa using hm)
    refine H.trans ?_
    unfold n capGridSize
    apply le_trans _ (le_max_right _ _)
    simp only [Fintype.card_fin]
    apply Nat.mul_le_mul_left
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_two]
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  change Fintype.card (CapacityClone (fun v=>capGridSlotCount D (capGridVertexMass ed x v)))≤n at hV
  have hVerts : verts.length≤n := by simpa [verts,capGridCloneVertices] using hV
  obtain ⟨hO,hQ⟩ :=
    cap_sampling_ordinary_uncompressed_charged_budget A.incidence A.weight n hn verts
      (cap_grid_mem_clone_vertices cnt) hN hRanks A.toCloneRefinement.weight_feasible
  have hk : Fintype.card {e : A.Piece // 2≤(A.incidence e).card}≤n :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hN
  have hSS : samplingOrdinarySizeBudget A.Piece n≤S := by
    unfold samplingOrdinarySizeBudget S
    gcongr
  have hOrd : (capSamplingOrdinaryUncompressedCharged A.incidence A.weight n verts).2.1≤
      (n+1)*((n+1)*(n*samplingGaussianLevelBudget (n+n) n n))+
        samplingDecomposeExtraEnvelope n (n+n)+(n+1)*samplingBasicRatEnvelope n+S+n*(2*S+1) := by
    apply hO.trans
    unfold samplingDecomposeExtraEnvelope samplingGaussianLevelBudget
    gcongr
  have hQuery : (capSamplingOrdinaryUncompressedCharged A.incidence A.weight n verts).2.2≤
      (n+1)*samplingBasicQueryEnvelope n (n+n)+n*n*(S+1) := by
    apply hQ.trans
    unfold samplingBasicQueryEnvelope
    dsimp only
    gcongr
  unfold T capGridRunNonSingletonCharged
  rw [hB]
  refine ⟨?_,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cap_grid_initial_anchor_charge_bound ed h x)
      (B.all_slot_scalar_charge_polynomial hm)) (A.incidence_scalar_charge_polynomial hm)) hOrd
  · exact Nat.add_le_add (cap_grid_resident_merge_visits_bound ed D x B.anchor) hQuery

#print axioms cap_grid_run_non_singleton_charged_result
#print axioms cap_grid_run_non_singleton_charged_bound
end FKS
