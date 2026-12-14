import Suite.FKSSamplingCapacityMixedBase
import Suite.FKSSamplingCapacityDemandBridge

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

def capGridVertexOrder (V : Type) [Fintype V] [LinearOrder V] : List V :=
  (Finset.univ : Finset V).sort (·≤·)

def capGridRunIntegerTickets (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D)
    (x : E→ℕ) (hx : ∀ e,x e≤D) : Option (List (ℕ×Finset E)) :=
  (capGridRunMixedBase ed D hD x hx).map (fun L=>
    let R := commonDen (L.map Prod.fst)
    capGridSingletonSweep ed cap (capGridSingletonLabels ed) (fun e=>x e*R)
      (capGridVertexOrder V) (capGridLiftTickets D L))

theorem cap_grid_list_event_mem (L : List (SamplingAtom E)) (e : E) :
    capGridListEvent L (fun T=>decide (e∈T)=true)=LeanSuite.SamplingThinning.marginal e L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [capGridListEvent,List.map_cons,List.sum_cons,LeanSuite.SamplingThinning.marginal] at ih ⊢
    rw [ih]
    simp only [decide_eq_true_eq]

theorem cap_grid_run_integer_tickets_correct
    (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D) (x : E→ℕ)
    (hx : ∀ e,x e≤D) (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤cap v*D) :
    let n := capGridSize V (capGridBigLabels ed x).length
    ∃ P, capGridRunIntegerTickets ed cap D hD x hx=some P ∧
      0<capGridTicketMass P ∧ (∀ a∈P,CapacityMatching ed cap a.2) ∧
      P.length≤(n+1)*(1+samplingExplicitFuel n+n+n^2)+n+Fintype.card V*Fintype.card E ∧
      ∀ e, capGridTicketEvent P (fun T=>decide (e∈T))/(capGridTicketMass P:ℚ)=
        rationalDiscount (ed e).card*((x e:ℚ)/(D:ℚ)) := by
  let n := capGridSize V (capGridBigLabels ed x).length
  let verts := capGridVertexOrder V
  let cnt := fun v=>capGridSlotCount D (capGridMixedLoad ed x v)
  let K := fun v=>cap v-cnt v
  let labels := capGridSingletonLabels ed
  obtain ⟨L,S,hRun,hValid,hCnt,hSupport,hMass,hS,hGrid,hBad,hLen,hMarg⟩ :=
    cap_grid_run_mixed_base_correct ed D hD x hx cap hcap
  let R := commonDen (L.map Prod.fst)
  let M := capGridLiftTickets D L
  let W := capGridWorkingDen D L
  let P := capGridSingletonSweep ed cap labels (fun e=>x e*R) verts M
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
  obtain ⟨hPSize,hPMass,hPCap,hPEvt,hPNew⟩ :=
    cap_grid_singleton_sweep_correct ed cap labels (fun e=>x e*R) K verts
      (Finset.sort_nodup _ _) (fun v e=>(cap_grid_singleton_labels_mem ed v e).mp)
      (cap_grid_singleton_labels_nodup ed) M (hMv.symm ▸ hPos)
      (fun e=>by rw [hMv,hW]; exact Nat.mul_le_mul_right _ (hx e))
      hCap hAbs hLow (fun v _=>cap_grid_scaled_restore_demand ed x D hD cap v (hcap v) L hMass
        (fun a ha=>(hValid a ha).1) (hCnt v) (hBad v))
  have hPW : capGridTicketMass P=W := hPMass.trans hMv
  have hVsize : verts.length=Fintype.card V := by simp [verts,capGridVertexOrder]
  have hSsize (v : V) : (labels v).length≤Fintype.card E := by
    simp only [labels,capGridSingletonLabels,Finset.length_sort]
    exact Finset.card_le_univ _
  have hTSize : (verts.map (fun v=>(labels v).length)).sum≤verts.length*Fintype.card E := by
    have TT (J : List V) : (J.map (fun v=>(labels v).length)).sum≤J.length*Fintype.card E := by
      induction J with
      | nil => simp
      | cons v J ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
        have H := Nat.add_le_add (hSsize v) ih
        simpa only [Nat.add_comm] using H
    exact TT verts
  refine ⟨P,?_,hPW.symm ▸ hPos,hPCap,?_,?_⟩
  · simp [capGridRunIntegerTickets,hRun,P,labels,R,verts,M]
  · have hML : M.length=L.length := by simp [M,capGridLiftTickets]
    change P.length≤M.length+_ at hPSize
    rw [hML] at hPSize
    rw [hVsize] at hTSize
    change P.length≤(n+1)*(1+samplingExplicitFuel n+n+n^2)+n+_
    change L.length≤(n+1)*(1+samplingExplicitFuel n+n+n^2)+n at hLen
    omega
  · intro e
    by_cases hr : (ed e).card=1
    · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hr
      have hvL : v∈verts := (Finset.mem_sort (·≤·)).mpr (Finset.mem_univ _)
      have he : e∈labels v := (cap_grid_singleton_labels_mem ed v e).mpr hv
      have H := hPNew v hvL e he
      rw [H,hPW,hW,Nat.cast_mul,Nat.cast_mul,hr,show rationalDiscount 1=1 by norm_num [rationalDiscount],one_mul]
      have hRq : (R:ℚ)≠0 := by exact_mod_cast (commonDen_pos (L.map Prod.fst)).ne'
      have hDq : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
      field_simp <;> ring
    · have hNo (v : V) (he : e∈labels v) : False := by
        apply hr
        rw [(cap_grid_singleton_labels_mem ed v e).mp he,Finset.card_singleton]
      have H := hPEvt (fun T=>decide (e∈T)) (fun v _ T U hU=>by
        have hn : e∉U := fun hm=>hNo v (hU e hm)
        simp [Finset.mem_union,hn])
      rw [H,cap_grid_lift_tickets_event D L (fun a ha=>(hValid a ha).1),cap_grid_list_event_mem,hPW]
      have hWq : (W:ℚ)≠0 := by exact_mod_cast hPos.ne'
      rw [show capGridWorkingDen D L=W from rfl,mul_div_cancel_right₀ _ hWq,hMarg e]
      by_cases h : e∈capGridBigSet ed x
      · simp [h]
      · rw [if_neg h]
        have hh : x e=0 := by
          by_cases hz : x e=0
          · exact hz
          · have H := Finset.card_pos.mpr (hrank e)
            have h2 : 2≤(ed e).card := by omega
            exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,Nat.pos_of_ne_zero hz⟩)).elim
        simp [hh]

#print axioms cap_grid_run_integer_tickets_correct
end FKS
