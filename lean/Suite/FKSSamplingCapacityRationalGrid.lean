import Suite.FKSSamplingCapacityIntegerRational
import Suite.FKSSamplingCapacityIntegerGrid

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingRejection
set_option maxHeartbeats 5000000

variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]

theorem cap_grid_input_den_eq (q : E→ℚ) : capGridInputDen q=samplingInputDen q := by
  unfold capGridInputDen commonDen samplingInputDen
  rw [List.map_map]
  change (Multiset.map (Rat.den ∘ q) ((((Finset.univ : Finset E).sort (·≤·)) : List E) :
    Multiset E)).prod=_
  rw [Finset.sort_eq]
  rfl

def capGridRationalDrawBudget (n bits : ℕ) : ℕ :=
  bits+((n+1)*(1+samplingExplicitFuel n+n+n^2)+n)*capGridCloneBitBudget n (bits+1)

theorem cap_grid_run_rational_capacity_draw_budget
    (ed : E→Finset V) (cap : V→ℕ) (q : E→ℚ) (hq : ∀ e,0≤q e ∧ q e≤1)
    (hrank : ∀ e,(ed e).Nonempty)
    (hcap : ∀ v,(∑ e∈incidentEdges ed v,q e)≤(cap v:ℚ)) :
    let n := capGridSize V (capGridBigLabels ed (capGridInputMass q)).length
    let bits := samplingInputDenBits q
    ∃ P, capGridRunRationalCapacity ed cap q hq=some P ∧
      (∀ r<capGridTicketMass P,∃ T, capGridSampleTicket P r=some T ∧ CapacityMatching ed cap T) ∧
      (∀ e, capGridTicketEvent P (fun T=>decide (e∈T))/(capGridTicketMass P:ℚ)=
        rationalDiscount (ed e).card*q e) ∧
      let A := capGridTicketMass P
      Nat.clog 2 A≤capGridRationalDrawBudget n bits ∧
      (Nat.clog 2 A:ℝ)*(∑' k : ℕ,(1-(A:ℝ)/(roundSize A:ℝ))^k)≤
        2*(capGridRationalDrawBudget n bits:ℝ) := by
  intro n bits
  let D := capGridInputDen q
  let x := capGridInputMass q
  let hx := fun e=>cap_grid_input_mass_le q e (hq e).1 (hq e).2
  let b := capGridCapacityClip ed cap
  have hD := cap_grid_input_den_pos q
  have hCap := cap_grid_input_mass_feasible ed cap q (fun e=>(hq e).1) hcap
  obtain ⟨P,hRun,hP,hGrid,_,_,_⟩ := cap_grid_run_integer_tickets_grid ed b D hD x hx hrank
    (cap_grid_capacity_clip_feasible ed cap D x hx hCap)
  obtain ⟨P',hR',hValid',hM',hFair'⟩ := cap_grid_run_rational_capacity_correct ed cap q hq hrank hcap
  change capGridRunRationalCapacity ed cap q hq=some P at hRun
  have hEq : P'=P := Option.some.inj (hR'.symm.trans hRun)
  subst P'
  have H : D≤2^bits := by
    change capGridInputDen q≤_
    rw [cap_grid_input_den_eq]
    exact (sampling_input_den_bit_bound q).2
  have hClog : Nat.clog 2 D≤bits := (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp H
  have hLog : D.log2≤bits := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt hD.ne').mpr
    exact H.trans_lt (by rw [pow_succ]; have HP : 0<(2:ℕ)^bits := Nat.pow_pos (by decide); omega)
  have hW : Nat.clog 2 (capGridTicketMass P)≤capGridRationalDrawBudget n bits := by
    apply hGrid.trans
    change Nat.clog 2 D+((n+1)*(1+samplingExplicitFuel n+n+n^2)+n)*capGridCloneBitBudget n (D.log2+1)≤_
    unfold capGridRationalDrawBudget capGridCloneBitBudget
    gcongr
  refine ⟨P,hRun,hValid',hM',hW,?_⟩
  have hW' : (Nat.clog 2 (capGridTicketMass P):ℝ)≤(capGridRationalDrawBudget n bits:ℝ) := by
    exact_mod_cast hW
  exact hFair'.2.trans (mul_le_mul_of_nonneg_left hW' (by norm_num))

#print axioms cap_grid_run_rational_capacity_draw_budget
end FKS
