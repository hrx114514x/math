import Suite.FKSSamplingCapacityGlobal
import Suite.FKSSamplingExecutableOrdinary

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {E V P U : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
    [DecidableEq P] [Fintype P] [DecidableEq U] [Fintype U]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

def capacityProjectedList (f : P→E) (L : List (SamplingAtom P)) : List (SamplingAtom E) :=
  L.map (fun a=>(a.1,a.2.image f))

theorem capacity_projected_list_mass (f : P→E) (L : List (SamplingAtom P)) :
    samplingListMass (capacityProjectedList f L)=samplingListMass L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [capacityProjectedList,List.map_cons,samplingListMass,total] at ih ⊢; rw [ih]

theorem capacity_projected_list_marginal (C : CloneRefinement ed cap x U P)
    (L : List (SamplingAtom P)) (hL : admissible (Matching C.cloned) L) (e : E) :
    LeanSuite.SamplingThinning.marginal e (capacityProjectedList C.origin L)=
      ∑ p∈Finset.univ.filter (fun p=>C.origin p=e),LeanSuite.SamplingThinning.marginal p L := by
  classical
  let S := Finset.univ.filter (fun p=>C.origin p=e)
  induction L with
  | nil => simp [capacityProjectedList,LeanSuite.SamplingThinning.marginal]
  | cons a L ih =>
    have ha := (hL a List.mem_cons_self).2
    have hT : admissible (Matching C.cloned) L :=
      fun p hp=>hL p (List.mem_cons_of_mem _ hp)
    have H : (if e∈a.2.image C.origin then a.1 else 0)=
        ∑ p∈S,if p∈a.2 then a.1 else 0 := by
      by_cases he : e∈a.2.image C.origin
      · obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp he
        have hS : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hje⟩
        rw [if_pos he,Finset.sum_eq_single_of_mem j hS,if_pos hj]
        intro p hp hne
        apply if_neg
        intro hm
        exact hne (C.origin_injOn a.2 ha hm hj ((Finset.mem_filter.mp hp).2.trans hje.symm))
      · rw [if_neg he]
        symm
        apply Finset.sum_eq_zero
        intro p hp
        apply if_neg
        intro h
        exact he (Finset.mem_image.mpr ⟨p,h,(Finset.mem_filter.mp hp).2⟩)
    simp only [capacityProjectedList,List.map_cons,LeanSuite.SamplingThinning.marginal,Finset.sum_add_distrib]
    rw [show LeanSuite.SamplingThinning.marginal e (List.map (fun a : SamplingAtom P=>(a.1,a.2.image C.origin)) L)=
        (∑ p∈S,LeanSuite.SamplingThinning.marginal p L) from ih hT]
    exact congrArg (fun w : ℚ=>w+∑ p∈S,LeanSuite.SamplingThinning.marginal p L) H

theorem capacity_projected_list_valid (C : CloneRefinement ed cap x U P)
    (L : List (SamplingAtom P)) (hL : SamplingListProbability C.cloned L) :
    admissible (CapacityMatching ed cap) (capacityProjectedList C.origin L) ∧
      samplingListMass (capacityProjectedList C.origin L)=1 := by
  refine ⟨?_,(capacity_projected_list_mass C.origin L).trans hL.2⟩
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  exact ⟨(hL.1 p hp).1,C.project_capacity_matching p.2 (hL.1 p hp).2⟩

namespace CapacityGridSlotInput
variable (A : CapacityGridSlotInput ed cap)
variable [LinearOrder A.Piece]

/-- Run the actual ordinary solver on the actual common-cut instance.
Projection is one list map and changes no probability. A later capacity
singleton-restoration pass can still use this same ticket list. -/
def execGridClone (n : ℕ) (verts : List (CapacityClone cap)) : Option (List (SamplingAtom E)) :=
  (samplingExecOrdinary A.incidence A.weight n verts).map (capacityProjectedList Sigma.fst)

theorem exec_grid_clone_correct (n : ℕ) (hn : 2≤n) (verts : List (CapacityClone cap))
    (hV : ∀ v,v∈verts) (hN : Fintype.card A.Piece≤n)
    (hR : ∀ e,(ed e).card≤n) :
    ∃ L : List (SamplingAtom E), A.execGridClone n verts=some L ∧
      admissible (CapacityMatching ed cap) L ∧ samplingListMass L=1 ∧
      L.length≤(Fintype.card A.Piece+1)*(1+samplingExplicitFuel n+n+n*n)+Fintype.card A.Piece ∧
      ∀ e, LeanSuite.SamplingThinning.marginal e L=rationalDiscount (ed e).card*A.inputWeight e := by
  classical
  let C := A.toCloneRefinement
  have hRanks (p : A.Piece) : 1≤(A.incidence p).card ∧ (A.incidence p).card≤n := by
    rw [A.incidence_rank p]
    exact ⟨Finset.card_pos.mpr ⟨A.anchor p.1,A.anchor_mem p.1⟩,hR p.1⟩
  obtain ⟨L,D,hRun,hLaw,hLen,hM,_,_,_⟩ := sampling_exec_ordinary_correct A.incidence A.weight n hn
    verts hV hN hRanks C.weight_feasible
  refine ⟨capacityProjectedList Sigma.fst L,?_,(capacity_projected_list_valid C L hLaw).1,
    (capacity_projected_list_valid C L hLaw).2,?_,?_⟩
  · simp [execGridClone,hRun]
  · simpa only [capacityProjectedList,List.length_map] using hLen
  · intro e
    change LeanSuite.SamplingThinning.marginal e (capacityProjectedList C.origin L)=_
    rw [capacity_projected_list_marginal C L hLaw.1 e,←A.edge_exact_grid_weight e,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.1=e
    · have HH : LeanSuite.SamplingThinning.marginal p L=
          rationalDiscount (A.incidence p).card*A.weight p := by
        convert hM p using 1
        unfold listSampleMarginal
        congr 1
      rw [A.incidence_rank,h] at HH
      simpa only [C,CapacityGridSlotInput.toCloneRefinement,h,if_true] using HH
    · simp [C,CapacityGridSlotInput.toCloneRefinement,h]

#print axioms CapacityGridSlotInput.exec_grid_clone_correct
end CapacityGridSlotInput
end FKS
