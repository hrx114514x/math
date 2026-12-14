import Suite.FKSSamplingCapacityCircleRoots
import Suite.FKSSamplingCapacityLocalCircleWidths
import Suite.FKSSamplingCapacityMixedBaseGrid
import Suite.FKSSamplingCapacityDemandBridge

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

/-- Tracks actual circle states only; the initial law is the actual
projected clone law. The old and new prefix tapes, reduced endpoints,
widths, and modular displacements all fit a common width. -/
theorem cap_grid_circle_run_uniform_widths
    (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D) (x : E→ℕ)
    (hx : ∀ e,x e≤D) (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤cap v*D) :
    let n := capGridSize V (capGridBigLabels ed x).length
    let d := Nat.clog 2 D+
      ((n+1)*(1+samplingExplicitFuel n+n+n^2)+n)*capGridCloneBitBudget n (D.log2+1)
    ∃ L, capGridRunMixedBase ed D hD x hx=some L ∧
      let R := commonDen (L.map Prod.fst)
      let M := capGridLiftTickets D L
      let labels := capGridSingletonLabels ed
      let w (e : E) := x e*R
      let W := capGridTicketMass M
      0<W ∧ Nat.clog 2 W≤d ∧
      ∀ Q∈capGridSingletonRoots ed cap labels w (capGridVertexOrder V) M,
        capGridTicketMass Q=W ∧
        ∀ v,
          let T := capGridSortFree (capGridFree ed cap v) Q
          let old (i : ℕ) := (T[i]?.getD (0,∅)).1
          let newW (i : ℕ) := ((labels v)[i]?).elim 0 w
          let C := capGridCircleCuts T.length (labels v).length old newW
          let bits := Nat.clog 2 (Fintype.card E)+d
          (∀ i≤T.length,Nat.clog 2 (capacityTicketPrefix old i)≤bits) ∧
          (∀ i≤(labels v).length,Nat.clog 2 (capacityTicketPrefix newW i)≤bits) ∧
          ∀ r∈C, Nat.clog 2 r≤bits ∧ Nat.clog 2 (capacityTicketNext W C r)≤bits ∧
            Nat.clog 2 (capGridCirclePiece T.length (labels v).length old newW r).1≤bits ∧
            ∀ i<(labels v).length,
              Nat.clog 2 (capGridCircleDistance W (capacityTicketPrefix newW i) r)≤bits := by
  intro n d
  let verts := capGridVertexOrder V
  let cnt := fun v=>capGridSlotCount D (capGridMixedLoad ed x v)
  let K := fun v=>cap v-cnt v
  let labels := capGridSingletonLabels ed
  obtain ⟨L,S,hRun,hValid,hCnt,hSupport,hMass,hS,hSB,hGrid,hBad,hLen,hMarg⟩ :=
    cap_grid_run_mixed_base_grid ed D hD x hx cap hcap
  let R := commonDen (L.map Prod.fst)
  let M := capGridLiftTickets D L
  let W := capGridWorkingDen D L
  have hW : W=D*R := rfl
  have hMv : capGridTicketMass M=W := cap_grid_lift_tickets_mass D L (fun a ha=>(hValid a ha).1) hMass
  have hPos : 0<W := cap_grid_working_den_pos D hD L
  have hLiftCap (a : ℕ×Finset E) (ha : a∈M) : CapacityMatching ed cnt a.2 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (hValid b hb).2
  have hAbs (a : ℕ×Finset E) (ha : a∈M) (v : V) (hv : v∈verts) (e : E) (he : e∈labels v) : e∉a.2 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    intro hm
    have hr := (Finset.mem_filter.mp (hSupport b hb e hm)).2.1
    rw [(cap_grid_singleton_labels_mem ed _ _).mp he] at hr
    simp at hr
  have hCap (a : ℕ×Finset E) (ha : a∈M) : CapacityMatching ed cap a.2 :=
    fun v=>(hLiftCap a ha v).trans (hCnt v)
  have hLow (a : ℕ×Finset E) (ha : a∈M) (v : V) (_ : v∈verts) :
      K v≤capGridFree ed cap v a.2 :=
    Nat.sub_le_sub_left (hLiftCap a ha v) _
  have HB : Nat.clog 2 W≤d := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp
    have h0 := cap_grid_working_den_bounds D S hS L hGrid
    have h1 : D≤2^(Nat.clog 2 D) := Nat.le_pow_clog (by decide : 1<(2:ℕ)) _
    have h2 : S≤2^(Nat.clog 2 S) := Nat.le_pow_clog (by decide : 1<(2:ℕ)) _
    have H : D*S^L.length≤2^(Nat.clog 2 D+L.length*Nat.clog 2 S) := by
      rw [pow_add,mul_comm L.length (Nat.clog 2 S),pow_mul]
      exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _)
    refine h0.trans (H.trans ?_)
    unfold d
    gcongr <;> norm_num
  have hWt (e : E) : x e*R≤capGridTicketMass M := by
    rw [hMv,hW]
    exact Nat.mul_le_mul_right _ (hx e)
  have hRoots := cap_grid_singleton_roots_preserve_grid ed cap labels (fun e=>x e*R) K verts
    (Finset.sort_nodup _ _) (fun v e=>(cap_grid_singleton_labels_mem ed v e).mp)
    (cap_grid_singleton_labels_nodup ed) M (hMv.symm ▸ hPos) hWt hCap hAbs hLow
    (fun v _=>cap_grid_scaled_restore_demand ed x D hD cap v (hcap v) L hMass
      (fun a ha=>(hValid a ha).1) (hCnt v) (hBad v))
  refine ⟨L,hRun,hMv.symm ▸ hPos,hMv.symm ▸ HB,?_⟩
  intro Q hQ
  have hQM := (hRoots Q hQ).1
  refine ⟨hQM,?_⟩
  intro v T old newW C bits
  obtain ⟨hOld,hNew,hCut⟩ :=
    cap_grid_local_circle_widths ed cap v (labels v) (fun e=>x e*R) Q
      (hQM.symm ▸ (hMv.symm ▸ hPos)) (fun e _=>hQM.symm ▸ hWt e)
  have hB0 : Nat.clog 2 (capGridTicketMass Q)≤d := by rw [hQM,hMv]; exact HB
  have hLe : Nat.clog 2 (capGridTicketMass Q)≤bits := by unfold bits; omega
  have hSize : (labels v).length≤Fintype.card E := by
    unfold labels capGridSingletonLabels
    rw [Finset.length_sort]
    exact Finset.card_le_univ _
  have hB1 := Nat.add_le_add (Nat.clog_mono_right 2 hSize) hB0
  refine ⟨fun i hi=>(hOld i hi).trans hLe,fun i hi=>(hNew i hi).trans hB1,?_⟩
  intro r hr
  obtain ⟨hR,hN,hF,hMod⟩ := hCut r hr
  have hLeM : Nat.clog 2 (capGridTicketMass M)≤bits := hQM ▸ hLe
  rw [hQM] at hN hMod
  exact ⟨hR.trans hLe,hN.trans hLeM,hF.trans hLe,fun i hi=>(hMod i hi).trans hLeM⟩

#print axioms cap_grid_circle_run_uniform_widths
end FKS
