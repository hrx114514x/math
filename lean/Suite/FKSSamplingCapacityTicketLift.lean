import Suite.FKSSamplingCapacitySingletonVertex
import Suite.FKSSamplingCapacitySlotSharp
import Suite.FKSSamplingExecutableFairHandoff

namespace FKS
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 4800000
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E]

def capGridRationalNumerator (D : ℕ) (q : ℚ) : ℕ :=
  q.num.toNat*(D/q.den)

theorem cap_grid_rational_numerator_value (D : ℕ) (q : ℚ) (hq : 0≤q) (hD : q.den∣D) :
    (capGridRationalNumerator D q:ℚ)=q*(D:ℚ) := by
  have hZ := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hCast : (q.num.toNat:ℚ)=(q.num:ℚ) := by exact_mod_cast hZ
  have hDN : D/q.den*q.den=D := Nat.div_mul_cancel hD
  have hQ : (q.den:ℚ)≠0 := by exact_mod_cast q.den_pos.ne'
  have hM : (D/q.den:ℕ)=(D/q.den:ℕ) := rfl
  have HH : (((D/q.den:ℕ):ℚ)*(q.den:ℚ))=D := by exact_mod_cast hDN
  calc
    _ = (q.num:ℚ)*((D/q.den:ℕ):ℚ) := by rw [capGridRationalNumerator,Nat.cast_mul,hCast]
    _ = ((q.num:ℚ)/(q.den:ℚ))*(D:ℚ) := by rw [←HH]; field_simp
    _ = _ := by rw [Rat.num_div_den]

def capGridWorkingDen (I : ℕ) (L : List (SamplingAtom E)) : ℕ :=
  I*commonDen (L.map Prod.fst)

theorem cap_grid_working_den_pos (I : ℕ) (hi : 0<I) (L : List (SamplingAtom E)) :
    0<capGridWorkingDen I L := Nat.mul_pos hi (commonDen_pos _)

theorem cap_grid_working_den_bounds (I D : ℕ) (hD : 0<D) (L : List (SamplingAtom E))
    (hGrid : ∀ a∈L,denominatorGrid D a.1) :
    capGridWorkingDen I L≤I*D^L.length := by
  apply Nat.mul_le_mul_left
  have H : ∀ q∈L.map Prod.fst,denominatorGrid D q := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact hGrid _ ha
  simpa only [List.length_map] using list_common_den_grid_bound D hD (L.map Prod.fst) H

theorem cap_grid_working_den_dvd (I : ℕ) (L : List (SamplingAtom E))
    (a : SamplingAtom E) (ha : a∈L) : a.1.den∣capGridWorkingDen I L := by
  apply Nat.dvd_mul_left_of_dvd
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨a.1,List.mem_map_of_mem ha,rfl⟩

def capGridLiftTickets (I : ℕ) (L : List (SamplingAtom E)) : List (ℕ×Finset E) :=
  L.map (fun a=>(capGridRationalNumerator (capGridWorkingDen I L) a.1,a.2))

theorem cap_grid_lift_tickets_event_fixed (D : ℕ) (L : List (SamplingAtom E))
    (hL : ∀ a∈L,0≤a.1) (hDiv : ∀ a∈L,a.1.den∣D) (f : Finset E→Bool) :
    capGridTicketEvent (L.map (fun a=>(capGridRationalNumerator D a.1,a.2))) f=
      capGridListEvent L (fun T=>f T=true)*(D:ℚ) := by
  induction L with
  | nil => simp [capGridTicketEvent,capGridListEvent]
  | cons a L ih =>
    simp only [capGridTicketEvent,capGridListEvent,List.map_cons,List.sum_cons] at ih ⊢
    rw [add_mul,←ih (fun b hb=>hL b (List.mem_cons_of_mem _ hb))
      (fun b hb=>hDiv b (List.mem_cons_of_mem _ hb))]
    by_cases h : f a.2=true
    · simp [h,cap_grid_rational_numerator_value D a.1
        (hL a List.mem_cons_self) (hDiv a List.mem_cons_self)]
    · simp [h]

theorem cap_grid_lift_tickets_event (I : ℕ) (L : List (SamplingAtom E))
    (hL : ∀ a∈L,0≤a.1) (f : Finset E→Bool) :
    capGridTicketEvent (capGridLiftTickets I L) f=
      capGridListEvent L (fun T=>f T=true)*(capGridWorkingDen I L:ℚ) :=
  cap_grid_lift_tickets_event_fixed _ L hL (cap_grid_working_den_dvd I L) f

theorem cap_grid_lift_tickets_mass (I : ℕ) (L : List (SamplingAtom E))
    (hL : ∀ a∈L,0≤a.1) (hM : samplingListMass L=1) :
    capGridTicketMass (capGridLiftTickets I L)=capGridWorkingDen I L := by
  have H := cap_grid_lift_tickets_event I L hL (fun _=>true)
  have HT (M : List (SamplingAtom E)) : (M.map Prod.fst).sum=samplingListMass M := by
    induction M with
    | nil => rfl
    | cons a M ih => simp [samplingListMass,total,ih]
  have HM : (L.map Prod.fst).sum=1 := (HT L).trans hM
  simp only [capGridTicketEvent,capGridListEvent,if_true,HM,one_mul] at H
  have HH : (capGridTicketMass (capGridLiftTickets I L):ℚ)=(capGridWorkingDen I L:ℚ) := by
    simpa only [capGridTicketMass,Nat.cast_list_sum,List.map_map,Function.comp_def] using H
  exact_mod_cast HH

#print axioms cap_grid_lift_tickets_event
#print axioms cap_grid_lift_tickets_mass
end FKS
