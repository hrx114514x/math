import Suite.FKSSamplingCapacityCloneWidths

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {m : ℕ} {V : Type} [Fintype V] [LinearOrder V]

theorem cap_grid_vertex_mass_le (ed : Fin m→Finset V) (x : Fin m→ℕ)
    (D : ℕ) (hx : ∀ e,x e≤D) (v : V) :
    capGridVertexMass ed x v≤m*D := by
  unfold capGridVertexMass
  calc
    _ ≤ ∑ _∈incidentEdges ed v,D := Finset.sum_le_sum (fun e _=>hx e)
    _ = (incidentEdges ed v).card*D := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))

/-- Packed resident-bin probes, physical slot preparation, overlap
transport, and literal common-cut/clone construction obey one width
1+clog₂(m)+clog₂(D) for the tracked intermediates. D is the actual
integer grid. No grid is chosen after the fact. -/
theorem cap_grid_actual_front_uniform_widths
    (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card) (D : ℕ) (hD : 0<D)
    (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D)
    (cap : V→ℕ) (hC : ∀ v,capGridVertexMass ed x v≤cap v*D) :
    let cnt (v : V) := capGridSlotCount D (capGridVertexMass ed x v)
    let d := 1+Nat.clog 2 m+Nat.clog 2 D
    ∃ B : CapacityGridAnchored ed cnt,capGridActualCertifiedFront ed h D hD x hx=some B ∧
      (∀ v, Nat.clog 2 (capGridVertexMass ed x v)≤d ∧
        Nat.clog 2 (capGridWholeSlots D (capGridVertexMass ed x v)*D)≤d) ∧
      (∀ v head,
        let jobs := (capGridDesignated B.anchor v).erase head
        ∀ l∈capGridMergeRoots jobs x D jobs.card id, ∀ a b,
          Nat.clog 2 (capGridBinLoad jobs x l a)≤d ∧
          Nat.clog 2 (capGridBinLoad jobs x l a+capGridBinLoad jobs x l b)≤d) ∧
      (∀ e v j, j<cnt v →
        let t := B.allocationOverlapEndpoints e v j
        let lo := max (t 0) (t 2)
        let hi := min (t 1) (t 3)
        (∀ i,Nat.clog 2 (t i)≤d) ∧ Nat.clog 2 lo≤d ∧ Nat.clog 2 hi≤d ∧
          Nat.clog 2 (hi-lo)≤d ∧ Nat.clog 2 (B.allocationCharged e v j).1≤d) ∧
      let A := B.toGridSlots
      ∀ (p : A.Piece) (v : V), v∈ed p.1 →
        Nat.clog 2 p.2.val≤d ∧
        Nat.clog 2 (capacityTicketNext (A.edge p.1) (A.cuts p.1) p.2.val)≤d ∧
        Nat.clog 2 (A.numerator p)≤d ∧
        (∀ a∈capGridSlotScanPrefixRoots (A.entry p.1 v) p.2.val (cnt v) 0 0,
          Nat.clog 2 a≤d) ∧ samplingRationalBitsBox ((2:ℤ)^d) (A.weight p) := by
  intro cnt d
  obtain ⟨B,hB,hD',_,_,hm⟩ := cap_grid_actual_certified_front_correct ed h D hD x hx cap hC
  have hTiny : Nat.clog 2 D≤d := by unfold d; omega
  have hPack : 1+Nat.clog 2 D≤d := by unfold d; omega
  have hWidth : Nat.clog 2 m+Nat.clog 2 D≤d := by unfold d; omega
  refine ⟨B,hB,?_,?_,?_,?_⟩
  · intro v
    have H := (cap_grid_clog_mul_budget _ _ _ (cap_grid_vertex_mass_le ed x D (fun e=>(hx e).2) v)).trans hWidth
    refine ⟨H,(Nat.clog_mono_right _ ?_).trans H⟩
    by_cases hz : capGridVertexMass ed x v=0
    · simp [capGridWholeSlots,hz]
    · have J := (cap_grid_positive_slot_layout D _ hD (Nat.pos_of_ne_zero hz)).2.2
      change capGridWholeSlots D (capGridVertexMass ed x v)*D+_=_ at J
      omega
  · intro v head jobs l hl a b
    have H := cap_grid_resident_merge_width jobs x D (fun e _=>(hx e).2) l hl
    exact ⟨(H.1 a).trans hTiny,(H.2 a b).trans hPack⟩
  · intro e v j hj t lo hi
    have ⟨hT,hL,hH,hS,hO⟩ := B.allocation_overlap_intermediates e v j hj (hm v)
    rw [hD'] at hT hL hH hS hO
    exact ⟨fun i=>(hT i).trans hWidth,hL.trans hWidth,hH.trans hWidth,hS.trans hWidth,hO.trans hTiny⟩
  · intro A p v hv
    have hScale : A.scale=D := hD'
    obtain ⟨hr,hn,hp,hPrefix,hR⟩ := A.literal_cut_and_slot_prefix_width p v hv
    rw [hScale] at hr hn hp hPrefix hR
    exact ⟨hr.trans hTiny,hn.trans hTiny,hp.trans hTiny,fun a ha=>(hPrefix a ha).trans hTiny,
      sampling_rat_box_mono _ hR (pow_le_pow_right₀ (by norm_num) hTiny)⟩

#print axioms cap_grid_actual_front_uniform_widths
end FKS
