import Suite.FKSSamplingCapacityCircle

namespace FKS
open scoped BigOperators
noncomputable section

def capacityTicketPrefix (w : ℕ→ℕ) (i : ℕ) : ℕ := ∑ j∈Finset.range i,w j

theorem capacity_ticket_prefix_succ (w : ℕ→ℕ) (i : ℕ) :
    capacityTicketPrefix w (i+1)=capacityTicketPrefix w i+w i := by
  unfold capacityTicketPrefix
  rw [Finset.sum_range_succ]

theorem capacity_ticket_prefix_mono (w : ℕ→ℕ) : Monotone (capacityTicketPrefix w) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [capacity_ticket_prefix_succ]
  omega

theorem capacity_ticket_prefix_cover (w : ℕ→ℕ) (n z : ℕ)
    (h : z<capacityTicketPrefix w n) :
    ∃ i<n,z∈Finset.Ico (capacityTicketPrefix w i) (capacityTicketPrefix w (i+1)) := by
  induction n with
  | zero => simp [capacityTicketPrefix] at h
  | succ n ih =>
    by_cases H : z<capacityTicketPrefix w n
    · obtain ⟨i,hi,hz⟩:=ih H
      exact ⟨i,hi.trans (Nat.lt_succ_self _),hz⟩
    · exact ⟨n,Nat.lt_succ_self n,Finset.mem_Ico.mpr ⟨le_of_not_gt H,h⟩⟩

theorem capacity_ticket_prefix_separate (w : ℕ→ℕ) (z i j : ℕ)
    (hi : z∈Finset.Ico (capacityTicketPrefix w i) (capacityTicketPrefix w (i+1)))
    (hj : z∈Finset.Ico (capacityTicketPrefix w j) (capacityTicketPrefix w (j+1))) :
    i=j := by
  have I := Finset.mem_Ico.mp hi
  have J := Finset.mem_Ico.mp hj
  rcases lt_trichotomy i j with H|H|H
  · exact (not_le_of_gt I.2) ((capacity_ticket_prefix_mono w (Nat.succ_le_of_lt H)).trans J.1) |>.elim
  · exact H
  · exact (not_le_of_gt J.2) ((capacity_ticket_prefix_mono w (Nat.succ_le_of_lt H)).trans I.1) |>.elim

def capacityTicketDrawing (D n : ℕ) (w : ℕ→ℕ) (r : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i=>r∈capacityTicketArc D (capacityTicketPrefix w i) (w i))

theorem capacity_ticket_drawing_size (D n : ℕ) (w : ℕ→ℕ) (r : ℕ)
    (D0 : 0<D) (rD : r<D) (wD : ∀ i<n,w i≤D) :
    (capacityTicketDrawing D n w r).card=
      capacityTicketPrefix w n/D+(if r<capacityTicketPrefix w n%D then 1 else 0) := by
  classical
  let S := capacityTicketDrawing D n w r
  let T := (Finset.range (capacityTicketPrefix w n)).filter (fun z=>z%D=r)
  have choose (i : ℕ) (hi : i∈S) :
      ∃ z∈Finset.Ico (capacityTicketPrefix w i) (capacityTicketPrefix w (i+1)),z%D=r := by
    have H := (Finset.mem_filter.mp hi).2
    unfold capacityTicketArc at H
    simpa only [capacity_ticket_prefix_succ] using Finset.mem_image.mp H
  let g (i : ℕ) (hi : i∈S) := (choose i hi).choose
  have M (i : ℕ) (hi : i∈S) := (choose i hi).choose_spec
  have Size : S.card=T.card := by
    apply Finset.card_bij g
    · intro i hi
      have hn := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,(M i hi).2⟩
      exact (Finset.mem_Ico.mp (M i hi).1).2.trans_le
        (capacity_ticket_prefix_mono w (Nat.succ_le_of_lt hn))
    · intro i hi j hj H
      exact capacity_ticket_prefix_separate w (g i hi) i j (M i hi).1 (H.symm ▸ (M j hj).1)
    · intro z hz
      obtain ⟨i,hi,zi⟩:=capacity_ticket_prefix_cover w n z (Finset.mem_range.mp (Finset.mem_filter.mp hz).1)
      have hs : i∈S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,?_⟩
        apply Finset.mem_image.mpr
        exact ⟨z,by simpa only [capacity_ticket_prefix_succ] using zi,(Finset.mem_filter.mp hz).2⟩
      refine ⟨i,hs,?_⟩
      apply capacity_ticket_arc_inj D (capacityTicketPrefix w i) (w i) (wD i hi)
      · change g i hs∈Finset.Ico (capacityTicketPrefix w i) (capacityTicketPrefix w i+w i)
        rw [←capacity_ticket_prefix_succ]
        exact (M i hs).1
      · change z∈Finset.Ico (capacityTicketPrefix w i) (capacityTicketPrefix w i+w i)
        rw [←capacity_ticket_prefix_succ]
        exact zi
      · exact (M i hs).2.trans (Finset.mem_filter.mp hz).2.symm
  exact Size.trans (capacity_ticket_vertical_count D (capacityTicketPrefix w n) r D0 rD)

theorem capacity_ticket_drawing_marginal (D n : ℕ) (w : ℕ→ℕ)
    (i : ℕ) (hi : i<n) (D0 : 0<D) (wD : w i≤D) :
    (((Finset.range D).filter (fun r=>i∈capacityTicketDrawing D n w r)).card)=w i := by
  classical
  have E : ((Finset.range D).filter (fun r=>i∈capacityTicketDrawing D n w r))=
      capacityTicketArc D (capacityTicketPrefix w i) (w i) := by
    ext r
    simp only [capacityTicketDrawing,Finset.mem_filter,Finset.mem_range,hi,true_and]
    exact ⟨And.right,fun R=>⟨capacity_ticket_arc_lt D0 R,R⟩⟩
  rw [E,capacity_ticket_arc_card _ _ _ wD]

/-- Given K guaranteed free slots and K+1 free slots on the first H
tickets, the consecutive interval method is always feasible. -/
theorem capacity_ticket_drawing_feasible (D n K H : ℕ) (w : ℕ→ℕ)
    (D0 : 0<D) (HD : H≤D) (wD : ∀ i<n,w i≤D)
    (S : capacityTicketPrefix w n≤K*D+H) (r : ℕ) (rD : r<D) :
    (capacityTicketDrawing D n w r).card≤K+(if r<H then 1 else 0) := by
  rw [capacity_ticket_drawing_size D n w r D0 rD wD]
  let X:=capacityTicketPrefix w n
  change X/D+(if r<X%D then 1 else 0)≤_
  change X≤_ at S
  have E : X/D*D+X%D=X := by simpa only [Nat.mul_comm] using Nat.div_add_mod X D
  by_cases R : r<H
  · rw [if_pos R]
    by_cases P : r<X%D
    · rw [if_pos P]
      have U : X/D≤K := by
        by_contra! Z
        have L := Nat.mul_le_mul_right D Z
        rw [Nat.succ_mul] at L
        omega
      omega
    · rw [if_neg P,add_zero]
      by_contra! Z
      have L := Nat.mul_le_mul_right D Z
      simp only [Nat.succ_eq_add_one,add_mul,one_mul] at L
      omega
  · rw [if_neg R,add_zero]
    have HH : H<D := lt_of_le_of_lt (le_of_not_gt R) rD
    have U : X/D≤K := by
      by_contra! Z
      have L := Nat.mul_le_mul_right D Z
      rw [Nat.succ_mul] at L
      omega
    by_cases Z : X/D=K
    · rw [Z] at E ⊢
      have L : X%D≤H := by omega
      rw [if_neg (show ¬r<X%D by omega),add_zero]
    · split <;> omega

#print axioms capacity_ticket_drawing_size
#print axioms capacity_ticket_drawing_marginal
#print axioms capacity_ticket_drawing_feasible
end
end FKS
