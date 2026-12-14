import Suite.FKSSamplingCapacityIntegerRun
import Suite.SamplingSampler

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingRejection
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

def capGridCapacityClip (ed : E→Finset V) (cap : V→ℕ) (v : V) : ℕ :=
  min (cap v) (incidentEdges ed v).card

theorem cap_grid_capacity_clip_feasible (ed : E→Finset V) (cap : V→ℕ) (D : ℕ)
    (x : E→ℕ) (hx : ∀ e,x e≤D)
    (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤cap v*D) (v : V) :
    (∑ e∈incidentEdges ed v,x e)≤capGridCapacityClip ed cap v*D := by
  have H : (∑ e∈incidentEdges ed v,x e)≤(incidentEdges ed v).card*D := by
    calc
      _ ≤ ∑ e∈incidentEdges ed v,D := Finset.sum_le_sum (fun e _=>hx e)
      _ = _ := by simp [nsmul_eq_mul]
  unfold capGridCapacityClip
  rcases le_total (cap v) (incidentEdges ed v).card with h|h
  · simpa [min_eq_left h] using hcap v
  · simpa [min_eq_right h] using H

def capGridRunClippedTickets (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D)
    (x : E→ℕ) (hx : ∀ e,x e≤D) : Option (List (ℕ×Finset E)) :=
  capGridRunIntegerTickets ed (capGridCapacityClip ed cap) D hD x hx

def capGridLookupTicket (L : List (ℕ×Finset E)) (r : ℕ) : Option ℕ :=
  locate (L.map Prod.fst) r

def capGridSampleTicket (L : List (ℕ×Finset E)) (r : ℕ) : Option (Finset E) :=
  (capGridLookupTicket L r).bind (fun i=>L[i]?.map Prod.snd)

theorem cap_grid_lookup_in_range (L : List (ℕ×Finset E)) (r : ℕ) :
    (∃ i, capGridLookupTicket L r=some i)↔r<capGridTicketMass L :=
  locate_exists_iff _ _

theorem cap_grid_locate_lt (w : List ℕ) (r i : ℕ) (h : locate w r=some i) : i<w.length := by
  induction w generalizing r i with
  | nil => simp [locate] at h
  | cons q w ih =>
    unfold locate at h
    split at h
    · cases h; simp
    · cases hw : locate w (r-q) with
      | none => simp [hw] at h
      | some j =>
        have H := ih _ _ hw
        simp only [hw,Option.map_some,Option.some.injEq] at h
        change some j.succ=some i at h
        have he : j.succ=i := Option.some.inj h
        subst i
        exact Nat.succ_lt_succ H

theorem cap_grid_sample_in_range (L : List (ℕ×Finset E)) (r : ℕ)
    (hr : r<capGridTicketMass L) : ∃ a∈L,capGridSampleTicket L r=some a.2 := by
  obtain ⟨i,hi⟩ := (cap_grid_lookup_in_range L r).mpr hr
  have hI : i<L.length := by simpa using cap_grid_locate_lt _ _ _ hi
  exact ⟨L[i],List.getElem_mem hI,by simp [capGridSampleTicket,hi,List.getElem?_eq_getElem hI]⟩

theorem cap_grid_run_clipped_fair_correct
    (ed : E→Finset V) (cap : V→ℕ) (D : ℕ) (hD : 0<D) (x : E→ℕ)
    (hx : ∀ e,x e≤D) (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤cap v*D) :
    ∃ P, capGridRunClippedTickets ed cap D hD x hx=some P ∧
      (∀ r<capGridTicketMass P,∃ T, capGridSampleTicket P r=some T ∧ CapacityMatching ed cap T) ∧
      (∀ e, capGridTicketEvent P (fun T=>decide (e∈T))/(capGridTicketMass P:ℚ)=
        rationalDiscount (ed e).card*((x e:ℚ)/(D:ℚ))) ∧
      let A := capGridTicketMass P
      (∀ i (hi : i<P.length),
        (∑' k : ℕ, ((roundSize A-A:ℕ):ℝ)^k*(P[i].1:ℝ)/(roundSize A:ℝ)^(k+1))=
          (P[i].1:ℝ)/(A:ℝ)) ∧
      (Nat.clog 2 A:ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)≤2*(Nat.clog 2 A:ℝ) := by
  obtain ⟨P,hRun,hD',hCap,_,hExact⟩ :=
    cap_grid_run_integer_tickets_correct ed (capGridCapacityClip ed cap) D hD x hx hrank
      (cap_grid_capacity_clip_feasible ed cap D x hx hcap)
  refine ⟨P,hRun,?_,hExact,?_,?_⟩
  · intro r hr
    obtain ⟨a,ha,hPick⟩ := cap_grid_sample_in_range P r hr
    refine ⟨a.2,hPick,fun v=>(hCap a ha v).trans ?_⟩
    exact min_le_left _ _
  · intro i hi
    exact exact_rejection_mass _ _ _ hD' (roundSize_bounds hD').1
  · exact fair_sampler_expected_bits _ hD'

#print axioms cap_grid_run_clipped_fair_correct
end FKS
