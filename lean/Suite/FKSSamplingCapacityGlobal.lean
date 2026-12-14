import Suite.FKSSamplingCapacityCommon
import Suite.FKSGroupCapacityPolynomialSize

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- Input to the exact common-cut front end, after the integer slot
allocator. Every positive edge has a single occupied designated slot
and every incidence is already on the shared integer scale. -/
structure CapacityGridSlotInput (ed : E→Finset V) (cap : V→ℕ) where
  scale : ℕ
  scale_pos : 0<scale
  edge : E→ℕ
  edge_pos : ∀ e,0<edge e
  edge_le : ∀ e,edge e≤scale
  entry : E→V→ℕ→ℕ
  row_total : ∀ e v, v∈ed e → capacityTicketPrefix (entry e v) (cap v)=edge e
  col_le : ∀ v (j : Fin (cap v)),
    (∑ e∈incidentEdges ed v,entry e v j.val)≤scale
  anchor : E→V
  anchor_mem : ∀ e,anchor e∈ed e
  anchor_slot : (e : E)→Fin (cap (anchor e))
  anchor_only : ∀ e j,0<entry e (anchor e) j→j=(anchor_slot e).val

namespace CapacityGridSlotInput
variable {ed : E→Finset V} {cap : V→ℕ} (A : CapacityGridSlotInput ed cap)

def cuts (e : E) : Finset ℕ :=
  capacityCommonTicketCuts (fun v : ↥(ed e)=>cap v.val) (fun v=>A.entry e v.val)

abbrev Piece := Sigma fun e : E=>↥(A.cuts e)

def numerator (p : A.Piece) : ℕ :=
  capacityTicketNext (A.edge p.1) (A.cuts p.1) p.2.val-p.2.val

def slotRaw (p : A.Piece) (v : V) : ℕ :=
  capacityScannedBaseTicket (cap v) (A.entry p.1 v) p.2.val

theorem cuts_spec (e : E) :
    A.cuts e⊆Finset.range (A.edge e) ∧
    (A.cuts e).card≤∑ v∈ed e,cap v ∧
    (∀ r∈A.cuts e,0<capacityTicketNext (A.edge e) (A.cuts e) r-r ∧
      capacityTicketNext (A.edge e) (A.cuts e) r-r≤A.edge e) ∧
    (∀ p : ↥(A.cuts e),∀ v∈ed e,A.slotRaw ⟨e,p⟩ v<cap v ∧ 0<A.entry e v (A.slotRaw ⟨e,p⟩ v)) ∧
    (∑ r∈A.cuts e,((capacityTicketNext (A.edge e) (A.cuts e) r-r:ℕ):ℚ))=(A.edge e:ℚ) ∧
    (∀ v∈ed e,∀ j<cap v,
      (∑ r∈A.cuts e,if capacityScannedBaseTicket (cap v) (A.entry e v) r=j then
        ((capacityTicketNext (A.edge e) (A.cuts e) r-r:ℕ):ℚ) else 0)=(A.entry e v j:ℚ)) := by
  classical
  letI : Nonempty ↥(ed e) := ⟨⟨A.anchor e,A.anchor_mem e⟩⟩
  obtain ⟨hS,hN,hPos,hB,hT,hMarg⟩ := capacity_ticket_common_slot_refinement_actual
    (A.edge e) (A.edge_pos e) (fun v : ↥(ed e)=>cap v.val) (fun v=>A.entry e v.val)
    (fun v=>A.row_total e v.val v.property)
  refine ⟨hS,?_,hPos,fun p v hv=>hB p.val p.property ⟨v,hv⟩,hT,
    fun v hv j hj=>hMarg ⟨v,hv⟩ j hj⟩
  exact hN.trans_eq (Finset.sum_subtype (ed e) (fun _=>Iff.rfl) cap).symm

theorem slot_bound (p : A.Piece) (v : ↥(ed p.1)) : A.slotRaw p v.val<cap v.val :=
  (A.cuts_spec p.1).2.2.2.1 p.2 _ v.property |>.1

def slot (p : A.Piece) (v : ↥(ed p.1)) : CapacityClone cap :=
  ⟨v.val,⟨A.slotRaw p v.val,A.slot_bound p v⟩⟩

def incidence (p : A.Piece) : Finset (CapacityClone cap) :=
  (ed p.1).attach.image (A.slot p)

def weight (p : A.Piece) : ℚ := (A.numerator p:ℚ)/(A.scale:ℚ)

def inputWeight (e : E) : ℚ := (A.edge e:ℚ)/(A.scale:ℚ)

theorem numerator_bounds (p : A.Piece) : 0<A.numerator p ∧ A.numerator p≤A.scale := by
  have H := (A.cuts_spec p.1).2.2.1 p.2.val p.2.property
  exact ⟨H.1,H.2.trans (A.edge_le p.1)⟩

theorem incidence_rank (p : A.Piece) : (A.incidence p).card=(ed p.1).card := by
  unfold incidence
  rw [Finset.card_image_of_injective,Finset.card_attach]
  intro a b h
  exact Subtype.ext (congrArg Sigma.fst h)

theorem incidence_project (p : A.Piece) : (A.incidence p).image Sigma.fst=ed p.1 := by
  unfold incidence
  rw [Finset.image_image]
  exact Finset.attach_image_val

theorem mem_incidence_iff (p : A.Piece) (v : V) (j : Fin (cap v)) :
    (⟨v,j⟩ : CapacityClone cap)∈A.incidence p ↔ v∈ed p.1 ∧ A.slotRaw p v=j.val := by
  constructor
  · intro h
    obtain ⟨u,_,he⟩:=Finset.mem_image.mp h
    have eq : u.val=v := congrArg Sigma.fst he
    cases u with
    | mk w hw =>
      change w=v at eq
      subst w
      refine ⟨hw,?_⟩
      exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · rintro ⟨hv,h⟩
    refine Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_attach _ _,?_⟩
    exact congrArg (Sigma.mk v) (Fin.ext h)

theorem anchor_hit (p : A.Piece) :
    (⟨A.anchor p.1,A.anchor_slot p.1⟩ : CapacityClone cap)∈A.incidence p := by
  refine (A.mem_incidence_iff p _ _).mpr ⟨A.anchor_mem p.1,?_⟩
  exact A.anchor_only _ _ ((A.cuts_spec p.1).2.2.2.1 p.2 _ (A.anchor_mem p.1)).2

theorem piece_count :
    Fintype.card A.Piece≤∑ e,∑ v∈ed e,cap v := by
  classical
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun e _=>(Fintype.card_coe (A.cuts e)).trans_le (A.cuts_spec e).2.1

theorem total_incidence_count :
    (∑ p : A.Piece,(A.incidence p).card)≤
      (Fintype.card V)*(∑ e,∑ v∈ed e,cap v) := by
  calc
    _ ≤ ∑ _ : A.Piece,Fintype.card V :=
      Finset.sum_le_sum (fun p _=>(A.incidence_rank p).trans_le (Finset.card_le_univ _))
    _ = Fintype.card V*Fintype.card A.Piece := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ A.piece_count

theorem numerator_bits (p : A.Piece) : (A.numerator p).log2+1≤A.scale.log2+1 := by
  obtain ⟨h0,hD⟩ := A.numerator_bounds p
  exact Nat.succ_le_succ ((Nat.le_log2 A.scale_pos.ne').mpr
    ((Nat.log2_self_le h0.ne').trans hD))

theorem fiber_weight (e : E) :
    (∑ r : ↥(A.cuts e),A.weight ⟨e,r⟩)=A.inputWeight e := by
  classical
  unfold weight inputWeight
  rw [←Finset.sum_div]
  change (∑ r : ↥(A.cuts e),((capacityTicketNext (A.edge e) (A.cuts e) r.val-r.val:ℕ):ℚ))/(A.scale:ℚ)=_
  rw [←Finset.sum_subtype (A.cuts e) (fun _=>Iff.rfl)
    (fun r=>((capacityTicketNext (A.edge e) (A.cuts e) r-r:ℕ):ℚ))]
  rw [(A.cuts_spec e).2.2.2.2.1]

theorem fiber_incidence_weight (e : E) (v : V) (j : Fin (cap v)) :
    (∑ r : ↥(A.cuts e), if (⟨v,j⟩ : CapacityClone cap)∈A.incidence ⟨e,r⟩ then
      A.weight ⟨e,r⟩ else 0)=if v∈ed e then (A.entry e v j.val:ℚ)/(A.scale:ℚ) else 0 := by
  classical
  by_cases hv : v∈ed e
  · simp only [A.mem_incidence_iff,hv,true_and,if_true,weight]
    have H (r : ↥(A.cuts e)) : (if A.slotRaw ⟨e,r⟩ v=j.val then
        (A.numerator ⟨e,r⟩:ℚ)/(A.scale:ℚ) else 0)=
        (if A.slotRaw ⟨e,r⟩ v=j.val then (A.numerator ⟨e,r⟩:ℚ) else 0)/(A.scale:ℚ) := by
      split <;> simp
    simp_rw [H]
    rw [←Finset.sum_div]
    change (∑ r : ↥(A.cuts e), if capacityScannedBaseTicket (cap v) (A.entry e v) r.val=j.val then
      ((capacityTicketNext (A.edge e) (A.cuts e) r.val-r.val:ℕ):ℚ) else 0)/(A.scale:ℚ)=_
    rw [←Finset.sum_subtype (A.cuts e) (fun _=>Iff.rfl)
      (fun r=>if capacityScannedBaseTicket (cap v) (A.entry e v) r=j.val then
        ((capacityTicketNext (A.edge e) (A.cuts e) r-r:ℕ):ℚ) else 0)]
    rw [(A.cuts_spec e).2.2.2.2.2 v hv _ j.isLt]
  · simp [A.mem_incidence_iff,hv]

theorem slot_exact_grid_load (v : V) (j : Fin (cap v)) :
    (∑ p : A.Piece, if (⟨v,j⟩ : CapacityClone cap)∈A.incidence p then A.weight p else 0)≤1 := by
  classical
  rw [Fintype.sum_sigma]
  simp_rw [A.fiber_incidence_weight,←Finset.sum_filter,←Finset.sum_div]
  apply (div_le_iff₀ (by exact_mod_cast A.scale_pos : (0:ℚ)<A.scale)).mpr
  simp only [one_mul]
  exact_mod_cast A.col_le v j

theorem edge_exact_grid_weight (e : E) :
    (∑ p : A.Piece, if p.1=e then A.weight p else 0)=A.inputWeight e := by
  classical
  rw [Fintype.sum_sigma]
  have H (f : E) :
      (∑ r : ↥(A.cuts f),if f=e then A.weight ⟨f,r⟩ else 0)=
        if f=e then A.inputWeight e else 0 := by
    by_cases h : f=e
    · subst f
      simpa only [if_true,eq_self] using A.fiber_weight e
    · simp [h]
  simp_rw [H]
  simp

/-- Actual clone data, equipped with the already-proved mathematical
refinement interface. Every returned weight is the exposed integer
numerator over the original common denominator. -/
noncomputable def toCloneRefinement :
    CloneRefinement ed cap (fun e=>(A.inputWeight e:ℝ)) (CapacityClone cap) A.Piece where
  vertex := Sigma.fst
  origin := Sigma.fst
  cloned := A.incidence
  weight := fun p=>(A.weight p:ℝ)
  cap_slots := fun v=>(capacityClone_slots cap v).le
  origin_proj := A.incidence_project
  origin_rank := A.incidence_rank
  origin_unsplit := by
    intro p q h HD
    have hp := A.anchor_hit p
    have hq := A.anchor_hit q
    have H := congrArg (fun e=>(⟨A.anchor e,A.anchor_slot e⟩ : CapacityClone cap)) h
    exact Finset.disjoint_left.mp HD hp (Eq.mp (congrArg (fun u=>u∈A.incidence q) H.symm) hq)
  weight_feasible := by
    classical
    refine ⟨fun p=>?_,?_⟩
    · apply Rat.cast_nonneg.mpr
      exact (div_nonneg
        (by exact_mod_cast (A.numerator_bounds p).1.le : (0:ℚ)≤A.numerator p)
        (by exact_mod_cast A.scale_pos.le : (0:ℚ)≤A.scale) : (0:ℚ)≤A.weight p)
    · rintro ⟨v,j⟩
      rw [Finset.sum_filter]
      have H : ((∑ p : A.Piece, if (⟨v,j⟩ : CapacityClone cap)∈A.incidence p then A.weight p else 0 : ℚ):ℝ)≤1 :=
        by exact_mod_cast A.slot_exact_grid_load v j
      push_cast [apply_ite] at H
      exact H
  weight_sum := by
    classical
    intro e
    rw [Finset.sum_filter]
    have H : ((∑ p : A.Piece, if p.1=e then A.weight p else 0 : ℚ):ℝ)=(A.inputWeight e:ℝ) :=
      congrArg (fun r : ℚ=>(r:ℝ)) (A.edge_exact_grid_weight e)
    push_cast [apply_ite] at H
    exact H

#print axioms CapacityGridSlotInput.toCloneRefinement
#print axioms CapacityGridSlotInput.piece_count
#print axioms CapacityGridSlotInput.total_incidence_count
#print axioms CapacityGridSlotInput.numerator_bits

end CapacityGridSlotInput
end FKS
