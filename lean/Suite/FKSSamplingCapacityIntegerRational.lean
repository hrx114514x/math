import Suite.FKSSamplingCapacityIntegerFair

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingRejection
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

def capGridInputDen (q : E→ℚ) : ℕ :=
  commonDen (((Finset.univ : Finset E).sort (·≤·)).map q)

theorem cap_grid_input_den_pos (q : E→ℚ) : 0<capGridInputDen q :=
  commonDen_pos _

theorem cap_grid_input_den_dvd (q : E→ℚ) (e : E) : (q e).den∣capGridInputDen q := by
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨q e,List.mem_map.mpr ⟨e,
    (Finset.mem_sort (·≤·)).mpr (Finset.mem_univ _),rfl⟩,rfl⟩

def capGridInputMass (q : E→ℚ) (e : E) : ℕ :=
  capGridRationalNumerator (capGridInputDen q) (q e)

theorem cap_grid_input_mass_exact (q : E→ℚ) (e : E) (hq : 0≤q e) :
    (capGridInputMass q e:ℚ)=q e*(capGridInputDen q:ℚ) :=
  cap_grid_rational_numerator_value _ _ hq (cap_grid_input_den_dvd q e)

theorem cap_grid_input_mass_le (q : E→ℚ) (e : E) (h0 : 0≤q e) (h1 : q e≤1) :
    capGridInputMass q e≤capGridInputDen q := by
  have H : (capGridInputMass q e:ℚ)≤(capGridInputDen q:ℚ) := by
    rw [cap_grid_input_mass_exact q e h0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (show (0:ℚ)≤capGridInputDen q by positivity)
  exact_mod_cast H

theorem cap_grid_input_mass_feasible (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ)
    (h0 : ∀ e,0≤q e) (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) (v : V) :
    (∑ e∈incidentEdges ed v,capGridInputMass q e)≤cap v*capGridInputDen q := by
  have H : ((∑ e∈incidentEdges ed v,capGridInputMass q e : ℕ):ℚ)≤
      ((cap v*capGridInputDen q:ℕ):ℚ) := by
    push_cast
    simp_rw [cap_grid_input_mass_exact q _ (h0 _)]
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcap v) (by positivity)
  exact_mod_cast H

def capGridRunRationalCapacity (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ)
    (hq : ∀ e,0≤q e ∧ q e≤1) : Option (List (ℕ×Finset E)) :=
  capGridRunClippedTickets ed cap (capGridInputDen q) (cap_grid_input_den_pos q)
    (capGridInputMass q) (fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2)

theorem cap_grid_run_rational_capacity_correct
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    ∃ P, capGridRunRationalCapacity ed cap q hq=some P ∧
      (∀ r<capGridTicketMass P,∃ T, capGridSampleTicket P r=some T ∧ CapacityMatching ed cap T) ∧
      (∀ e, capGridTicketEvent P (fun T=>decide (e∈T))/(capGridTicketMass P:ℚ)=
        rationalDiscount (ed e).card*q e) ∧
      let A := capGridTicketMass P
      (∀ i (hi : i<P.length),
        (∑' k : ℕ, ((roundSize A-A:ℕ):ℝ)^k*(P[i].1:ℝ)/(roundSize A:ℝ)^(k+1))=
          (P[i].1:ℝ)/(A:ℝ)) ∧
      (Nat.clog 2 A:ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)≤2*(Nat.clog 2 A:ℝ) := by
  obtain ⟨P,hRun,hCap,hExact,hFair⟩ := cap_grid_run_clipped_fair_correct ed cap
    (capGridInputDen q) (cap_grid_input_den_pos q) (capGridInputMass q)
    (fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2) hrank
    (cap_grid_input_mass_feasible ed cap q (fun e=>(hq e).1) hcap)
  refine ⟨P,hRun,hCap,?_,hFair⟩
  intro e
  rw [hExact e,cap_grid_input_mass_exact q e (hq e).1]
  have hd : (capGridInputDen q:ℚ)≠0 := by exact_mod_cast (cap_grid_input_den_pos q).ne'
  rw [mul_div_cancel_right₀ _ hd]

#print axioms cap_grid_run_rational_capacity_correct
end FKS
