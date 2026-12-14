import Suite.FKSSamplingCapacityAllocateWidths
import Suite.FKSSamplingCapacityResidentWidths
import Suite.FKSSamplingCapacityExecSharp
import Suite.FKSSamplingNestedDecompositionWidth
import Suite.FKSSamplingGaussianForwardBits

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5600000
set_option linter.unusedSectionVars false

/-- All cumulative endpoint operands that the actual slot scan
forms, not just its final selected slot. -/
def capGridSlotScanPrefixRoots (w : ℕ→ℕ) (r : ℕ) : ℕ→ℕ→ℕ→List ℕ
  | 0,_,a => [a]
  | k+1,i,a =>
    let b := a+w i
    a::(if r<b then [b] else capGridSlotScanPrefixRoots w r k (i+1) b)

theorem cap_grid_slot_scan_prefix_roots (w : ℕ→ℕ) (r k i : ℕ) :
    ∀ a∈capGridSlotScanPrefixRoots w r k i (capacityTicketPrefix w i),
      ∃ j, i≤j ∧ j≤(i+k) ∧ a=capacityTicketPrefix w j := by
  induction k generalizing i with
  | zero =>
    intro a ha
    exact ⟨i,le_rfl,by omega,by simpa [capGridSlotScanPrefixRoots] using ha⟩
  | succ k ih =>
    intro a ha
    simp only [capGridSlotScanPrefixRoots,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact ⟨i,le_rfl,by omega,rfl⟩
    · by_cases h : r<capacityTicketPrefix w i+w i
      · simp only [h,if_true,List.mem_singleton] at ha
        exact ⟨i+1,by omega,by omega,ha.trans (capacity_ticket_prefix_succ _ _).symm⟩
      · simp only [h,if_false] at ha
        rw [←capacity_ticket_prefix_succ w i] at ha
        obtain ⟨j,hj,hK,hE⟩ := ih (i+1) a ha
        exact ⟨j,by omega,by omega,hE⟩

namespace CapacityGridSlotInput
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable {ed : E→Finset V} {cap : V→ℕ} (A : CapacityGridSlotInput ed cap)

theorem literal_cut_and_slot_prefix_width (p : A.Piece) (v : V) (hv : v∈ed p.1) :
    let d := Nat.clog 2 A.scale
    Nat.clog 2 p.2.val≤d ∧
    Nat.clog 2 (capacityTicketNext (A.edge p.1) (A.cuts p.1) p.2.val)≤d ∧
    Nat.clog 2 (A.numerator p)≤d ∧
    (∀ a∈capGridSlotScanPrefixRoots (A.entry p.1 v) p.2.val (cap v) 0 0,
      Nat.clog 2 a≤d) ∧
    samplingRationalBitsBox ((2:ℤ)^d) (A.weight p) := by
  intro d
  have ht := Finset.mem_range.mp ((A.cuts_spec p.1).1 p.2.property)
  have hnext := (capacity_ticket_next_cap (A.edge p.1) (A.cuts p.1) p.2.val).trans (A.edge_le p.1)
  have hn := (A.numerator_bounds p).2
  refine ⟨Nat.clog_mono_right _ (ht.le.trans (A.edge_le p.1)),
    Nat.clog_mono_right _ hnext,Nat.clog_mono_right _ hn,?_,?_⟩
  · intro a ha
    have H0 : capacityTicketPrefix (A.entry p.1 v) 0=0 := by simp [capacityTicketPrefix]
    have ha' : a∈capGridSlotScanPrefixRoots (A.entry p.1 v) p.2.val (cap v) 0
        (capacityTicketPrefix (A.entry p.1 v) 0) := by simpa only [H0] using ha
    obtain ⟨j,_,hj,rfl⟩ := cap_grid_slot_scan_prefix_roots _ _ _ _ _ ha'
    rw [Nat.zero_add] at hj
    apply Nat.clog_mono_right
    exact ((capacity_ticket_prefix_mono _ hj).trans_eq (A.row_total p.1 v hv)).trans (A.edge_le p.1)
  · have hDq : (0:ℚ)<A.scale := by exact_mod_cast A.scale_pos
    have Hq : 0≤A.weight p ∧ A.weight p≤1 := by
      unfold weight
      refine ⟨by positivity,(div_le_iff₀ hDq).mpr ?_⟩
      simp only [one_mul]
      exact_mod_cast hn
    exact sampling_box_of_unit_grid (A.scale:ℤ) (A.numerator p:ℤ) _ (A.weight p)
      (by exact_mod_cast A.scale_pos)
      (by exact_mod_cast (Nat.le_pow_clog (by decide : 1<(2:ℕ)) A.scale))
      (by simp only [weight,Int.cast_natCast]) Hq.1 Hq.2

#print axioms literal_cut_and_slot_prefix_width
end CapacityGridSlotInput
end FKS
