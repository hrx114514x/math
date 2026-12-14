import Suite.FKSSamplingCapacityIntegerRational
import Suite.FKSSamplingCapacityCompressBits

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning LeanSuite.SamplingRejection
set_option maxHeartbeats 5500000
set_option linter.unusedSectionVars false
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

def capGridNormalizedAtoms (P : List (ℕ×Finset E)) : List (SamplingAtom E) :=
  P.map (fun a=>((a.1:ℚ)/(capGridTicketMass P:ℚ),a.2))

theorem cap_grid_ticket_normalized_tot (P : List (ℕ×Finset E)) (D : ℕ) :
    total (P.map (fun a=>((a.1:ℚ)/(D:ℚ),a.2)))=(capGridTicketMass P:ℚ)/(D:ℚ) := by
  induction P with
  | nil => simp [total,capGridTicketMass]
  | cons a P ih => simp [total,ih,capGridTicketMass,Nat.cast_add,add_div]

theorem cap_grid_ticket_normalized_marginal (P : List (ℕ×Finset E)) (D : ℕ) (e : E) :
    listSampleMarginal e (P.map (fun a=>((a.1:ℚ)/(D:ℚ),a.2)))=
      capGridTicketEvent P (fun T=>decide (e∈T))/(D:ℚ) := by
  induction P with
  | nil => simp [capGridTicketEvent,listSampleMarginal,LeanSuite.SamplingThinning.marginal]
  | cons a P ih =>
    change (if e∈a.2 then (a.1:ℚ)/(D:ℚ) else 0)+listSampleMarginal e _=_
    rw [ih]
    by_cases h : e∈a.2 <;> simp [capGridTicketEvent,h,add_div]

theorem cap_grid_ticket_normalized_law (P : List (ℕ×Finset E)) (ok : Finset E→Prop)
    (hp : 0<capGridTicketMass P) (h : ∀ a∈P,ok a.2) :
    CapSamplingListProbability ok (capGridNormalizedAtoms P) ∧
    ∀ a∈capGridNormalizedAtoms P,denominatorGrid (capGridTicketMass P) a.1 := by
  have hQ : (capGridTicketMass P:ℚ)≠0 := by exact_mod_cast hp.ne'
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨div_nonneg (by positivity) (by positivity),h b hb⟩
  · rw [capGridNormalizedAtoms,cap_grid_ticket_normalized_tot,div_self hQ]
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨(b.1:ℤ),by simpa only [Int.cast_natCast] using div_mul_cancel₀ (b.1:ℚ) hQ⟩

def capGridCompressTickets (P : List (ℕ×Finset E)) : Option (List (SamplingAtom E)×ℕ) :=
  samplingExecCompress ((Finset.univ : Finset E).sort (·≤·)) (P.length+1) (capGridNormalizedAtoms P)

def capGridRunRationalCapacityCompressed (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ)
    (hq : ∀ e,0≤q e ∧ q e≤1) : Option (List (SamplingAtom E)×ℕ) :=
  (capGridRunRationalCapacity ed cap q hq).bind capGridCompressTickets

theorem cap_grid_compress_tickets_correct (P : List (ℕ×Finset E)) (ok : Finset E→Prop)
    (hp : 0<capGridTicketMass P) (h : ∀ a∈P,ok a.2) :
    ∃ L C, capGridCompressTickets P=some (L,C) ∧
      CapSamplingListProbability ok L ∧ L.length≤Fintype.card E+1 ∧
      0<C ∧ C≤samplingCircuitPivotBound (Fintype.card E)^P.length ∧
      (∀ a∈L,denominatorGrid (capGridTicketMass P*C) a.1) ∧
      ∀ e,listSampleMarginal e L=capGridTicketEvent P (fun T=>decide (e∈T))/(capGridTicketMass P:ℚ) := by
  let cols := (Finset.univ : Finset E).sort (·≤·)
  let A := capGridNormalizedAtoms P
  have hLen : A.length=P.length := by simp [A,capGridNormalizedAtoms]
  obtain ⟨hA,hGrid⟩ := cap_grid_ticket_normalized_law P ok hp h
  have hc (e : E) : e∈cols := by simp [cols]
  obtain ⟨L,C,hRun,hC,hL,hLaw,hMarg,hGrid'⟩ :=
    cap_sampling_exec_compress_correct cols hc ok (P.length+1) A hA (by omega)
  have hB := cap_sampling_exec_compress_product_bound cols hc ok (P.length+1) A L C hA
    (by omega) hRun
  rw [hLen] at hB
  refine ⟨L,C,hRun,hLaw,hL,hC,hB,hGrid' _ hGrid,?_⟩
  intro e
  rw [hMarg e]
  exact cap_grid_ticket_normalized_marginal P _ e

theorem cap_grid_run_rational_compressed_correct
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    ∃ L C W,
      capGridRunRationalCapacityCompressed ed cap q hq=some (L,C) ∧
      CapSamplingListProbability (CapacityMatching ed cap) L ∧
      L.length≤Fintype.card E+1 ∧ 0<C ∧ 0<W ∧
      (∀ a∈L,denominatorGrid (W*C) a.1) ∧
      ∀ e,listSampleMarginal e L=rationalDiscount (ed e).card*q e := by
  let D := capGridInputDen q
  let x := capGridInputMass q
  let hx := fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2
  let b := capGridCapacityClip ed cap
  have hD := cap_grid_input_den_pos q
  have hCap := cap_grid_input_mass_feasible ed cap q (fun e=>(hq e).1) hcap
  obtain ⟨P,hRun,hP,hFeas,hLen,hMass⟩ := cap_grid_run_integer_tickets_correct ed b D hD x hx hrank
    (cap_grid_capacity_clip_feasible ed cap D x hx hCap)
  have hUse (a : ℕ×Finset E) (ha : a∈P) : CapacityMatching ed cap a.2 :=
    fun v=>(hFeas a ha v).trans (min_le_left _ _)
  obtain ⟨L,C,hComp,hLaw,hSize,hC,_,hGrid,hM⟩ :=
    cap_grid_compress_tickets_correct P (CapacityMatching ed cap) hP hUse
  refine ⟨L,C,capGridTicketMass P,?_,hLaw,hSize,hC,hP,hGrid,?_⟩
  · change capGridRunRationalCapacity ed cap q hq=some P at hRun
    simp [capGridRunRationalCapacityCompressed,hRun,hComp]
  · intro e
    rw [hM,hMass,show (x e:ℚ)=q e*(D:ℚ) from cap_grid_input_mass_exact q e (hq e).1]
    have hd : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
    rw [mul_div_cancel_right₀ _ hd]

#print axioms cap_grid_run_rational_compressed_correct
end FKS
