import Suite.FKSSamplingCapacityExecSharp
import Suite.FKSSamplingFairPolynomialBudget

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {m : ℕ} {V : Type} [Fintype V] [LinearOrder V]

def capGridCloneBitBudget (n bits : ℕ) : ℕ :=
  2*(n*bits)+n*(n+n)*(2*n+1)+samplingExplicitBitCap n*samplingExplicitFuel n+2*(n+1)*(n+1)

theorem cap_grid_run_non_singleton_sharp_grid
    (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D)
    (cap : V→ℕ) (hcap : ∀ v, capGridVertexMass ed x v≤cap v*D) :
    let cnt (v : V) := capGridSlotCount D (capGridVertexMass ed x v)
    ∃ L S, capGridRunNonSingleton ed h D hD x hx=some L ∧
      admissible (CapacityMatching ed cnt) L ∧
      (∀ v,cnt v≤cap v) ∧ samplingListMass L=1 ∧
      0<S ∧ Nat.clog 2 S≤capGridCloneBitBudget (capGridSize V m) (D.log2+1) ∧
      (∀ a∈L, denominatorGrid S a.1) ∧
      (∀ v (hv : cnt v≠0), capGridListEvent L (fun T=>cnt v≤projectedDegree ed T v)≤
        (capGridSlotLimit D (capGridVertexMass ed x v) 0:ℚ)/(D:ℚ)) ∧
      L.length≤((capGridSize V m)+1)*(1+samplingExplicitFuel (capGridSize V m)+
        capGridSize V m+(capGridSize V m)^2)+capGridSize V m ∧
      ∀ e, LeanSuite.SamplingThinning.marginal e L=rationalDiscount (ed e).card*(x e/D) := by
  let n := capGridSize V m
  let cnt (v : V) := capGridSlotCount D (capGridVertexMass ed x v)
  obtain ⟨B,hB,hD',hx',hcap',hm⟩ := cap_grid_actual_certified_front_correct ed h D hD x hx cap hcap
  let A := B.toGridSlots
  letI := capGridPieceOrder A
  let C := A.toCloneRefinement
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
  obtain ⟨L,S,hRun,hLaw,hLen,hM,hS,hSB,hGrid⟩ := sampling_exec_ordinary_correct A.incidence A.weight n hn
    verts (cap_grid_mem_clone_vertices cnt) hN hRanks C.weight_feasible
  have hMarg (p : A.Piece) :
      LeanSuite.SamplingThinning.marginal p L=rationalDiscount (A.incidence p).card*A.weight p := by
    convert hM p using 1
    unfold listSampleMarginal
    congr 1
  change ∃ L S, _
  refine ⟨capacityProjectedList Sigma.fst L,S,?_,(capacity_projected_list_valid C L hLaw).1,
    hcap',(capacity_projected_list_valid C L hLaw).2,hS,?_,?_,?_,?_,?_⟩
  · simp only [capGridRunNonSingleton,hB,Option.some_bind]
    change (samplingExecOrdinary A.incidence A.weight n verts).map (capacityProjectedList Sigma.fst)=_
    rw [hRun]
    rfl
  · have Hnum := ordinary_grid_numeric_bits A.incidence A.weight n
    have Hbudget := sampling_ordinary_grid_budget_le A.incidence A.weight n hN
    have Hlog : Nat.clog 2 S≤samplingFairGridBudget A.weight (CapacityClone cnt) n :=
      ((Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp (hSB.trans Hnum)).trans Hbudget
    have hBits : samplingInputDenBits A.weight≤n*(D.log2+1) := by
      have H := A.total_grid_bits
      change samplingInputDenBits A.weight≤Fintype.card A.Piece*(B.scale.log2+1) at H
      rw [hD'] at H
      exact H.trans (Nat.mul_le_mul_right _ hN)
    have hClone : Fintype.card (CapacityClone cnt)≤n := by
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
    refine Hlog.trans ?_
    unfold samplingFairGridBudget capGridCloneBitBudget
    have Hc : max 1 (Fintype.card (CapacityClone cnt))≤n := max_le (by omega) hClone
    gcongr
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hGrid b hb
  · intro v hv
    let j : Fin (cnt v) := ⟨0,Nat.pos_of_ne_zero hv⟩
    have H := cap_grid_full_degree_probability B L hLaw.1 hMarg v j
    have Hl := (cap_grid_actual_front_limit B hB).1
    rw [Hl,hD'] at H
    exact H
  · simpa only [capacityProjectedList,List.length_map,pow_two] using
      (show L.length≤(n+1)*(1+samplingExplicitFuel n+n+n*n)+n from by
        apply hLen.trans; gcongr)
  · intro e
    have EqA : A.inputWeight e=(x e:ℚ)/(D:ℚ) := by
      change (B.mass e:ℚ)/(B.scale:ℚ)=_
      rw [hx',hD']
    rw [←EqA]
    change LeanSuite.SamplingThinning.marginal e (capacityProjectedList C.origin L)=_
    rw [capacity_projected_list_marginal C L hLaw.1 e,←A.edge_exact_grid_weight e,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases he : p.1=e
    · have HH := hMarg p
      rw [A.incidence_rank,he] at HH
      simp only [C,CapacityGridSlotInput.toCloneRefinement,he,if_true] at *
      exact HH
    · simp [C,CapacityGridSlotInput.toCloneRefinement,he]

#print axioms cap_grid_run_non_singleton_sharp_grid
end FKS
