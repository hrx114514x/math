import Suite.FKSSamplingCapacityCircleFast
import Suite.FKSSamplingCapacityScan

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false

private theorem cap_grid_circle_explicit_cuts_old_indices
    (n m a K : ℕ) (baseW newW free : ℕ→ℕ)
    (an : a≤n) (D0 : 0<capacityTicketPrefix baseW n)
    (wD : ∀ i<m,newW i≤capacityTicketPrefix baseW n)
    (load : capacityTicketPrefix newW m ≤K*capacityTicketPrefix baseW n+capacityTicketPrefix baseW a)
    (low : ∀ i<n,K≤free i) (high : ∀ i<a,K+1≤free i) :
    let D := capacityTicketPrefix baseW n
    let base := capacityBaseTicket n baseW
    let single := capacityTicketDrawing D m newW
    let C := capacityBaseCuts n baseW ∪ capacityTicketCuts D m newW
    C⊆Finset.range D ∧ C.card≤n+m ∧
      (∀ c∈C,(single c).card≤free (base c)) ∧
      (∑ c∈C,((capacityTicketNext D C c-c:ℕ):ℚ))=(D:ℚ) ∧
      (∀ i<n,(∑ c∈C,if base c=i then ((capacityTicketNext D C c-c:ℕ):ℚ) else 0)=(baseW i:ℚ)) ∧
      (∀ e<m,(∑ c∈C,if e∈single c then ((capacityTicketNext D C c-c:ℕ):ℚ) else 0)=(newW e:ℚ)) := by
  classical
  let D := capacityTicketPrefix baseW n
  let H := capacityTicketPrefix baseW a
  let base := capacityBaseTicket n baseW
  let single := capacityTicketDrawing D m newW
  let B := capacityBaseCuts n baseW
  let T := capacityTicketCuts D m newW
  let C := B∪T
  have B0 : 0∈B := capacity_base_cuts_zero n baseW D0
  have T0 : 0∈T := capacity_ticket_zero_cut D m newW
  have Bc : B.card≤n := capacity_base_cuts_card n baseW
  have Tc : T.card≤m+1 := capacity_ticket_cuts_card D m newW
  have BD : B⊆Finset.range D := fun r hr=>Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  have CD : C⊆Finset.range D := Finset.union_subset BD (capacity_ticket_cuts_in_range D m newW D0)
  have C0 : 0∈C := Finset.mem_union_left _ B0
  have Sz : C.card≤n+m := by
    have intersect : 1≤(B∩T).card := Finset.card_pos.mpr ⟨0,Finset.mem_inter.mpr ⟨B0,T0⟩⟩
    have s := Finset.card_union_add_card_inter B T
    change C.card+(B∩T).card=B.card+T.card at s
    omega
  have HD : H≤D := capacity_ticket_prefix_mono baseW an
  let state (r : ℕ) := (base r,single r)
  have still (r s : ℕ) (rs : r≤s) (sD : s<D) (N : ∀ c∈C,¬(r<c∧c≤s)) :
      state r=state s := by
    change (base r,single r)=(base s,single s)
    exact Prod.ext
      (capacity_base_cuts_const n baseW r s rs sD (fun c h=>N c (Finset.mem_union_left _ h)))
      (capacity_ticket_drawing_cuts D m newW r s D0 wD rs sD (fun c h=>N c (Finset.mem_union_right _ h)))
  have good (r : ℕ) (rD : r<D) : (single r).card≤free (base r) := by
    have h := capacity_ticket_drawing_feasible D m K H newW D0 HD wD load r rD
    by_cases hr : r<H
    · rw [if_pos hr] at h
      exact h.trans (high (base r) (capacity_base_high_prefix n a baseW an r hr))
    · rw [if_neg hr,add_zero] at h
      exact h.trans (low (base r) (capacity_base_ticket_spec n baseW r rD).1)
  refine ⟨CD,Sz,fun c hc=>good c (Finset.mem_range.mp (CD hc)),?_,?_,?_⟩
  · have N := capacity_ticket_weighted_by_cut D C state C0 CD still (fun _=>1)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using N.symm
  · intro i hi
    have S := capacity_ticket_weighted_by_cut D C state C0 CD still
      (fun p=>if p.1=i then 1 else 0)
    simp only [state,mul_ite,mul_one,mul_zero,rational_ticket_count] at S
    exact S.symm.trans (congrArg (fun z : ℕ=>(z:ℚ)) (capacity_base_ticket_exact n baseW i hi))
  · intro e he
    have S := capacity_ticket_weighted_by_cut D C state C0 CD still
      (fun p=>if e∈p.2 then 1 else 0)
    simp only [state,mul_ite,mul_one,mul_zero,rational_ticket_count] at S
    exact S.symm.trans (congrArg (fun z : ℕ=>(z:ℚ))
      (capacity_ticket_drawing_marginal D m newW e he D0 (wD e he)))

def capGridCircleCuts (n m : ℕ) (baseW newW : ℕ→ℕ) : Finset ℕ :=
  capacityBaseCuts n baseW ∪ capacityTicketCuts (capacityTicketPrefix baseW n) m newW

def capGridCirclePiece (n m : ℕ) (baseW newW : ℕ→ℕ) (c : ℕ) :
    ℕ × ℕ × Finset ℕ :=
  let D := capacityTicketPrefix baseW n
  (capacityTicketNext D (capGridCircleCuts n m baseW newW) c-c,
    capacityScannedBaseTicket n baseW c,capGridCircleDrawing D m newW c)

theorem cap_grid_circle_piece_correct
    (n m a K : ℕ) (baseW newW free : ℕ→ℕ)
    (an : a≤n) (D0 : 0<capacityTicketPrefix baseW n)
    (wD : ∀ i<m,newW i≤capacityTicketPrefix baseW n)
    (load : capacityTicketPrefix newW m ≤K*capacityTicketPrefix baseW n+capacityTicketPrefix baseW a)
    (low : ∀ i<n,K≤free i) (high : ∀ i<a,K+1≤free i) :
    let D := capacityTicketPrefix baseW n
    let C := capGridCircleCuts n m baseW newW
    let p := capGridCirclePiece n m baseW newW
    C.card≤n+m ∧
    (∀ c∈C, 0<(p c).1 ∧ (p c).1≤D ∧ (p c).2.1<n ∧ (p c).2.2.card≤free (p c).2.1) ∧
    (∑ c∈C,((p c).1:ℚ))=(D:ℚ) ∧
    (∀ i<n,(∑ c∈C,if (p c).2.1=i then ((p c).1:ℚ) else 0)=(baseW i:ℚ)) ∧
    (∀ e<m,(∑ c∈C,if e∈(p c).2.2 then ((p c).1:ℚ) else 0)=(newW e:ℚ)) := by
  let D := capacityTicketPrefix baseW n
  let C := capGridCircleCuts n m baseW newW
  let p := capGridCirclePiece n m baseW newW
  obtain ⟨hC,hcard,hfree,hsum,hbase,hnew⟩ :=
    cap_grid_circle_explicit_cuts_old_indices n m a K baseW newW free an D0 wD load low high
  change C⊆Finset.range D at hC
  have hLt (c : ℕ) (hc : c∈C) : c<D := Finset.mem_range.mp (hC hc)
  have hI (c : ℕ) (hc : c∈C) : (p c).2.1=capacityBaseTicket n baseW c :=
    capacity_scanned_base_ticket_eq n baseW c (hLt c hc)
  have hJ (c : ℕ) (hc : c∈C) : (p c).2.2=capacityTicketDrawing D m newW c :=
    cap_grid_circle_drawing_eq D m newW c D0 (hLt c hc) wD
  refine ⟨hcard,?_,hsum,?_,?_⟩
  · intro c hc
    have hnext := capacity_ticket_next_cap D C c
    have hpos := capacity_ticket_next_strict (D:=D) (C:=C) (c:=c) (hLt c hc)
    refine ⟨by change 0<capacityTicketNext D C c-c; omega,
      by change capacityTicketNext D C c-c≤D; omega,?_,?_⟩
    · rw [hI c hc]
      exact (capacity_base_ticket_spec n baseW c (hLt c hc)).1
    · rw [hI c hc,hJ c hc]
      exact hfree c hc
  · intro i hi
    calc
      _ = ∑ c∈C,if capacityBaseTicket n baseW c=i then ((p c).1:ℚ) else 0 :=
        Finset.sum_congr rfl (fun c hc=>by rw [hI c hc])
      _ = (baseW i:ℚ) := hbase i hi
  · intro e he
    calc
      _ = ∑ c∈C,if e∈capacityTicketDrawing D m newW c then ((p c).1:ℚ) else 0 :=
        Finset.sum_congr rfl (fun c hc=>by rw [hJ c hc])
      _ = (newW e:ℚ) := hnew e he

#print axioms cap_grid_circle_piece_correct
end FKS
