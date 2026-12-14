import Suite.FKSSamplingCapacityTicketLift
import Suite.FKSSamplingCapacityMixedBase
import Suite.FKSSamplingCapacityCircleDemand
import Suite.FKSSamplingCapacitySingletonSweep

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

theorem cap_grid_list_event_complement (L : List (SamplingAtom E)) (p : Finset E→Prop)
    [DecidablePred p] :
    capGridListEvent L p + capGridListEvent L (fun T=>¬p T)=samplingListMass L := by
  induction L with
  | nil => simp [capGridListEvent,samplingListMass,total]
  | cons a L ih =>
    simp only [capGridListEvent,samplingListMass,total,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : p a.2 <;> simp only [h,if_false,if_true,not_true_eq_false,not_false_eq_true] <;> linarith

theorem cap_grid_list_event_eq_on_atoms (L : List (SamplingAtom E))
    (p q : Finset E→Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a∈L,p a.2 ↔ q a.2) : capGridListEvent L p=capGridListEvent L q := by
  unfold capGridListEvent
  congr 1
  exact List.map_congr_left (fun a ha=>by simp [h a ha])

theorem cap_grid_scaled_restore_demand (ed : E→Finset V) (x : E→ℕ) (D : ℕ) (hD : 0<D)
    (cap : V→ℕ) (v : V)
    (hcap : (∑ e∈incidentEdges ed v,x e)≤cap v*D)
    (L : List (SamplingAtom E)) (hMass : samplingListMass L=1)
    (hWeight : ∀ a∈L,0≤a.1)
    (hCnt : capGridSlotCount D (capGridMixedLoad ed x v)≤cap v)
    (hBad : capGridSlotCount D (capGridMixedLoad ed x v)≠0 →
      capGridListEvent L (fun T=>capGridSlotCount D (capGridMixedLoad ed x v)≤projectedDegree ed T v)≤
      (capGridSlotLimit D (capGridMixedLoad ed x v) 0:ℚ)/(D:ℚ)) :
    let R := commonDen (L.map Prod.fst)
    let M := capGridLiftTickets D L
    let K := cap v-capGridSlotCount D (capGridMixedLoad ed x v)
    ((capGridSingletonLabels ed v).map (fun e=>x e*R)).sum≤
      K*capGridTicketMass M+
      ((M.filter (fun a=>decide (K+1≤capGridFree ed cap v a.2))).map Prod.fst).sum := by
  intro R M K
  let load := capGridMixedLoad ed x v
  let count := capGridSlotCount D load
  let special := capGridSlotLimit D load 0
  let W := capGridWorkingDen D L
  let f := fun T=>decide (K+1≤capGridFree ed cap v T)
  let H := ((M.filter fun a=>f a.2).map Prod.fst).sum
  let Y := ((capGridSingletonLabels ed v).map x).sum
  have hW : W=D*R := rfl
  have hRM : capGridTicketMass M=W := cap_grid_lift_tickets_mass D L hWeight hMass
  have hY0 (ls : List E) : (ls.map (fun e=>x e*R)).sum=(ls.map x).sum*R := by
    induction ls with
    | nil => simp
    | cons e xs ih => simp [Nat.add_mul,ih]
  have hY : ((capGridSingletonLabels ed v).map (fun e=>x e*R)).sum=Y*R := hY0 _
  change count≤cap v at hCnt
  change _≤K*capGridTicketMass M+H
  rw [hRM,hY]
  have ht : load+Y≤cap v*D := (cap_grid_mixed_load_balance ed x v).trans hcap
  have hScaled : load*R+Y*R≤cap v*W := by
    rw [hW,←Nat.mul_assoc,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ ht
  have hLayout : (count=0 ∧ load*R=0) ∨
      (count=capGridWholeSlots D load+1 ∧ load*R=capGridWholeSlots D load*W+special*R) := by
    by_cases hz : load=0
    · left
      simp [count,capGridSlotCount,hz]
    · right
      refine ⟨if_neg hz,?_⟩
      have H := (cap_grid_positive_slot_layout D load hD (Nat.pos_of_ne_zero hz)).2.2
      change capGridWholeSlots D load*D+special=load at H
      rw [hW,←Nat.mul_assoc,←Nat.add_mul,H]
  have hHigh (hc : count≠0) : W≤special*R+H := by
    have hp (T : Finset E) : f T=true ↔ ¬count≤projectedDegree ed T v := by
      change (decide (K+1≤capGridFree ed cap v T)=true) ↔ _
      rw [decide_eq_true_eq]
      change cap v-count+1≤cap v-projectedDegree ed T v ↔ _
      have hc' := Nat.pos_of_ne_zero hc
      omega
    have HEvent := cap_grid_lift_tickets_event D L hWeight f
    rw [cap_grid_ticket_event_filter] at HEvent
    change (H:ℚ)=_ at HEvent
    rw [cap_grid_list_event_eq_on_atoms L _ (fun T=>¬count≤projectedDegree ed T v)
      (fun a _=>hp a.2)] at HEvent
    have HComp := cap_grid_list_event_complement L (fun T=>count≤projectedDegree ed T v)
    rw [hMass] at HComp
    have hb := hBad hc
    change capGridListEvent L (fun T=>count≤projectedDegree ed T v)≤(special:ℚ)/(D:ℚ) at hb
    have hdq : (0:ℚ)<D := by exact_mod_cast hD
    have hRQ : (0:ℚ)≤R := by positivity
    have hBadD := (le_div_iff₀ hdq).mp hb
    have Hbound := mul_le_mul_of_nonneg_right hBadD hRQ
    have hWQ : (W:ℚ)=(D:ℚ)*(R:ℚ) := by exact_mod_cast hW
    have Hbound' : capGridListEvent L (fun T=>count≤projectedDegree ed T v)*(W:ℚ)≤(special:ℚ)*(R:ℚ) := by
      rw [hWQ,←mul_assoc]
      exact Hbound
    have Htot := congrArg (fun q : ℚ=>q*(W:ℚ)) HComp
    change (capGridListEvent L (fun T=>count≤projectedDegree ed T v)+
      capGridListEvent L (fun T=>¬count≤projectedDegree ed T v))*(W:ℚ) = 1*(W:ℚ) at Htot
    rw [add_mul,one_mul,←HEvent] at Htot
    have Hgoal : (W:ℚ)≤(special:ℚ)*(R:ℚ)+(H:ℚ) := by linarith only [Htot,Hbound']
    exact_mod_cast Hgoal
  exact cap_grid_circle_ticket_demand W (cap v) count (capGridWholeSlots D load) (special*R)
    (load*R) (Y*R) H hCnt hLayout hScaled hHigh

#print axioms cap_grid_scaled_restore_demand
end FKS
