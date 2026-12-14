import Suite.FKSSamplingCapacityEndFront
import Suite.FKSSamplingCapacityBounds
import Suite.FKSSamplingCapacityProject

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {m : ℕ} {V : Type} [Fintype V] [LinearOrder V]

def capGridPieceOrder {ed : Fin m→Finset V} {cap : V→ℕ} (A : CapacityGridSlotInput ed cap) :
    LinearOrder A.Piece :=
  LinearOrder.lift' (fun p=>toLex (p.1,p.2.val)) (by
    intro p q h
    have H := toLex.injective h
    exact Sigma.subtype_ext (congrArg Prod.fst H) (congrArg Prod.snd H))

def capGridCloneOrder (cap : V→ℕ) : LinearOrder (CapacityClone cap) :=
  LinearOrder.lift' (fun p=>toLex (p.1,p.2.val)) (by
    rintro ⟨v,i⟩ ⟨w,j⟩ h
    have H := toLex.injective h
    have hv : v=w := congrArg Prod.fst H
    have hi : i.val=j.val := congrArg Prod.snd H
    subst w
    cases Fin.ext hi
    rfl)

def capGridCloneVertices {V : Type} [Fintype V] [LinearOrder V] (cap : V→ℕ) :
    List (CapacityClone cap) :=
  letI := capGridCloneOrder cap
  Finset.univ.sort (·≤·)

theorem cap_grid_mem_clone_vertices (cap : V→ℕ) (v : CapacityClone cap) :
    v∈capGridCloneVertices cap := by
  letI := capGridCloneOrder cap
  unfold capGridCloneVertices
  exact (Finset.mem_sort (·≤·)).mpr (Finset.mem_univ _)

def capGridSize (V : Type) [Fintype V] (m : ℕ) : ℕ :=
  max 2 (Fintype.card V*(m^2+1))

def capGridRunNonSingleton (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D) :
    Option (List (SamplingAtom (Fin m))) :=
  (capGridActualCertifiedFront ed h D hD x hx).bind fun B=>
    let A := B.toGridSlots
    letI := capGridPieceOrder A
    A.execGridClone (capGridSize V m) (capGridCloneVertices _)

theorem cap_grid_run_non_singleton_correct (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D)
    (cap : V→ℕ) (hcap : ∀ v, capGridVertexMass ed x v≤cap v*D) :
    ∃ L, capGridRunNonSingleton ed h D hD x hx=some L ∧
      admissible (CapacityMatching ed cap) L ∧ samplingListMass L=1 ∧
      L.length≤((capGridSize V m)+1)*(1+samplingExplicitFuel (capGridSize V m)+
        capGridSize V m+(capGridSize V m)^2)+capGridSize V m ∧
      ∀ e, LeanSuite.SamplingThinning.marginal e L=rationalDiscount (ed e).card*(x e/D) := by
  let n := capGridSize V m
  let cnt (v : V) := capGridSlotCount D (capGridVertexMass ed x v)
  obtain ⟨B,hB,hD',hx',hcap',hm⟩ := cap_grid_actual_certified_front_correct ed h D hD x hx cap hcap
  let A := B.toGridSlots
  letI := capGridPieceOrder A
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
  obtain ⟨L,hL,hProb,hMass,hLen,hM⟩ :=
    A.exec_grid_clone_correct n hn (capGridCloneVertices cnt) (cap_grid_mem_clone_vertices cnt) hN hR
  refine ⟨L,?_,?_,hMass,?_,?_⟩
  · simp only [capGridRunNonSingleton,hB,Option.some_bind]; exact hL
  · intro a ha
    refine ⟨(hProb a ha).1,?_⟩
    intro v
    exact ((hProb a ha).2 v).trans (hcap' v)
  · apply hLen.trans
    rw [pow_two]
    gcongr
  · intro e
    rw [hM]
    change _*((B.mass e:ℚ)/(B.scale:ℚ))=_
    rw [hx',hD']

#print axioms capGridRunNonSingleton
#print axioms cap_grid_run_non_singleton_correct
end FKS
