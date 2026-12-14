import Suite.FKSSamplingCapacityTerminalCloneBudget
import Suite.FKSSamplingCapacityUnifiedCapacity
import Suite.FKSSamplingCapacityAllDeficitMix

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- The actual clone front reached by the rational program. Its four
ordinary budget inputs are computed from genuine types and coordinates.
The per-basic predicate tracks the exact recursive deficit/mix receivers
with the local exponent certified below the common capacity exponent. -/
def CapGridActualRationalCloneWidth (ed : E→Finset V) (q : E→ℚ)
    (hq : ∀ e,0≤q e∧q e≤1) : Prop :=
  let D := capGridInputDen q
  let x := capGridInputMass q
  let b := capGridBigOrigin ed x
  let M := (capGridBigLabels ed x).length
  let n := capGridSize V M
  let C := fun v=>capGridSlotCount D (capGridVertexMass (ed ∘ b) (x ∘ b) v)
  ∃ B : CapacityGridAnchored (ed ∘ b) C,
    capGridActualCertifiedFront (ed ∘ b) (fun e=>(cap_grid_big_rank_pos ed x e).1)
      D (cap_grid_input_den_pos q) (x ∘ b)
      (fun e=>⟨(cap_grid_big_rank_pos ed x e).2,cap_grid_input_mass_le q (b e) (hq (b e)).1 (hq (b e)).2⟩)
      =some B ∧
    let A := B.toGridSlots
    letI : LinearOrder A.Piece := capGridPieceOrder A
    letI : LinearOrder (CapacityClone C) := capGridCloneOrder C
    let X := {e : A.Piece // 2≤(A.incidence e).card}
    letI : DecidableEq X := LinearOrder.toDecidableEq
    let ed' (e : X) := A.incidence e.val
    let q' (e : X) := A.weight e.val
    let cols := samplingOrdinaryBigCols A.incidence
    let verts := capGridCloneVertices C
    let d := samplingInputDenBits A.weight
    let s := samplingFairGridBudget A.weight (CapacityClone C) n
    let g := samplingTrackedOrdinaryWidth n (Fintype.card A.Piece) (Fintype.card (CapacityClone C)) d s
    let g' := samplingTrackedOrdinaryWidth n (Fintype.card X) (Fintype.card (CapacityClone C)) d s
    let w := capGridFullTrackedWidth E V n (samplingInputDenBits q)
    g'≤g ∧ g≤w ∧
    ∃ Atoms : List ((X→ℚ)×ℚ),
      samplingExecFractionalDecomposeCached ed' cols verts q'=some Atoms ∧
      ∀ a∈Atoms,samplingExecBasicDeficitMixWidth n ((2:ℤ)^g')
        (n+1) (CapacityClone C) {e : X // 0<a.1 e} (fun e=>ed' e.val) (fun e=>a.1 e.val)

theorem cap_grid_actual_rational_clone_width (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ)
    (hq : ∀ e,0≤q e∧q e≤1) (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    CapGridActualRationalCloneWidth ed q hq := by
  classical
  unfold CapGridActualRationalCloneWidth
  dsimp only
  let D := capGridInputDen q
  let x := capGridInputMass q
  let b := capGridBigOrigin ed x
  let M := (capGridBigLabels ed x).length
  let n := capGridSize V M
  let C := fun v=>capGridSlotCount D (capGridVertexMass (ed ∘ b) (x ∘ b) v)
  let hx := fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2
  have hD := cap_grid_input_den_pos q
  have hF := cap_grid_input_mass_feasible ed cap q (fun e=>(hq e).1) hcap
  have hbv (v : V) : capGridVertexMass (ed ∘ b) (x ∘ b) v≤cap v*D :=
    (Nat.le_add_right _ _).trans ((cap_grid_mixed_load_balance ed x v).trans (hF v))
  have hRank (e : Fin M) : 2≤((ed ∘ b) e).card := (cap_grid_big_rank_pos ed x e).1
  have hPos (e : Fin M) : 0<(x ∘ b) e ∧ (x ∘ b) e≤D := ⟨(cap_grid_big_rank_pos ed x e).2,hx (b e)⟩
  obtain ⟨B,hB,hD',hM,hC,hm⟩ :=
    cap_grid_actual_certified_front_correct (ed ∘ b) hRank D hD (x ∘ b) hPos cap hbv
  let A := B.toGridSlots
  letI : LinearOrder A.Piece := capGridPieceOrder A
  letI : LinearOrder (CapacityClone C) := capGridCloneOrder C
  let X := {e : A.Piece // 2≤(A.incidence e).card}
  letI : DecidableEq X := LinearOrder.toDecidableEq
  let ed' (e : X) := A.incidence e.val
  let q' (e : X) := A.weight e.val
  let cols := samplingOrdinaryBigCols A.incidence
  let verts := capGridCloneVertices C
  let d := samplingInputDenBits A.weight
  let s := samplingFairGridBudget A.weight (CapacityClone C) n
  let g := samplingTrackedOrdinaryWidth n (Fintype.card A.Piece) (Fintype.card (CapacityClone C)) d s
  let g' := samplingTrackedOrdinaryWidth n (Fintype.card X) (Fintype.card (CapacityClone C)) d s
  let w := capGridFullTrackedWidth E V n (samplingInputDenBits q)
  obtain ⟨he,hv,hd,hs,hr,hFeas⟩ := cap_grid_actual_clone_input_budget (ed ∘ b) hRank D (x ∘ b) B hD' hm
  obtain ⟨_,_,_,_,hW⟩ := cap_grid_full_width_receivers ed q
  have hlog := cap_grid_rational_input_log_budget q
  have hDle : D.log2+1≤samplingInputDenBits q+1 := Nat.add_le_add_right hlog _
  have hShell : capGridCloneBitBudget n (D.log2+1)≤capGridCloneBitBudget n (samplingInputDenBits q+1) := by
    unfold capGridCloneBitBudget
    gcongr
  have hWg : g≤w :=
    hW _ _ _ _ he hv (hd.trans (Nat.mul_le_mul_left _ hDle)) (hs.trans hShell)
  have hX : Fintype.card X≤Fintype.card A.Piece :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hXw : g'≤g := sampling_tracked_ordinary_width_mono n hX le_rfl le_rfl le_rfl
  have hCols (e : X) : e∈cols := by simp [cols,samplingOrdinaryBigCols]
  have hNd : cols.Nodup := Finset.sort_nodup _ _
  have hV (v : CapacityClone C) : v∈verts := cap_grid_mem_clone_vertices C v
  have hn : 2≤n := le_max_left _ _
  have hY : Feasible ed' (fun e=>(q' e:ℝ)) :=
    feasible_subtype A.incidence (fun e=>(A.weight e:ℝ)) hFeas (fun e=>2≤(A.incidence e).card)
  have hr' (e : X) : 2≤(ed' e).card ∧ (ed' e).card≤n := hr e.val
  have hne (e : X) : (ed' e).Nonempty :=
    Finset.card_pos.mp ((by decide : 0<2).trans_le (hr' e).1)
  obtain ⟨Atoms,hAtoms,_,_,_,_⟩ := sampling_exec_fractional_decompose_correct ed' cols verts
    hCols hNd hV q' hne hY
  have hCached : samplingExecFractionalDecomposeCached ed' cols verts q'=some Atoms :=
    (sampling_exec_fractional_decompose_cached_eq ed' cols hCols verts q').trans hAtoms
  refine ⟨B,hB,hXw,hWg,Atoms,hCached,?_⟩
  exact sampling_actual_decomposed_basic_deficit_mix_width ed' q' n d s hn cols verts
    hCols hNd hV (hX.trans he) hr' hY Atoms hCached

#print axioms cap_grid_actual_rational_clone_width
end FKS
