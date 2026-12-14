import Suite.FKSGroupCapacityFractionalSlot
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false

/-- The exact set of fair integers in one singleton's consecutive
interval after projection from the ray to the common denominator. -/
def capacityTicketArc (D a n : ℕ) : Finset ℕ :=
  (Finset.Ico a (a+n)).image (· % D)

theorem capacity_ticket_arc_inj (D a n : ℕ) (nD : n≤D) :
    Set.InjOn (· % D) (Finset.Ico a (a+n) : Set ℕ) := by
    intro x hx y hy m
    obtain ⟨hx1,hx2⟩:=Finset.mem_Ico.mp hx
    obtain ⟨hy1,hy2⟩:=Finset.mem_Ico.mp hy
    rcases le_total x y with le|le
    · have Md : x ≡ y [MOD D] := m
      have dd := (Nat.modEq_iff_dvd' le).mp Md
      have L : y-x < D := by omega
      have Z : y-x=0 := by
        by_contra Z
        exact (not_le_of_gt L) (Nat.le_of_dvd (Nat.pos_of_ne_zero Z) dd)
      omega
    · have Md : y ≡ x [MOD D] := m.symm
      have dd := (Nat.modEq_iff_dvd' le).mp Md
      have L : x-y < D := by omega
      have Z : x-y=0 := by
        by_contra Z
        exact (not_le_of_gt L) (Nat.le_of_dvd (Nat.pos_of_ne_zero Z) dd)
      omega

theorem capacity_ticket_arc_card (D a n : ℕ) (nD : n≤D) :
    (capacityTicketArc D a n).card=n := by
  rw [capacityTicketArc,Finset.card_image_of_injOn (capacity_ticket_arc_inj D a n nD)]
  simp

theorem capacity_ticket_arc_lt {D a n r : ℕ} (D0 : 0<D)
    (h : r∈capacityTicketArc D a n) : r<D := by
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp h
  exact Nat.mod_lt _ D0

/-- The number of integer points on the ray below total demand with a
specified circular coordinate. Every ticket gets floor(S/D) points,
and exactly the first S mod D tickets get one more. -/
theorem capacity_ticket_vertical_count (D S r : ℕ) (D0 : 0<D) (rD : r<D) :
    (((Finset.range S).filter (fun z=>z%D=r)).card)=S/D+(if r<S%D then 1 else 0) := by
  let K := S/D+(if r<S%D then 1 else 0)
  let g (q : ℕ) := q*D+r
  have ltG (q : ℕ) : g q<S↔q<K := by
    have E : S/D*D+S%D=S := by simpa only [Nat.mul_comm] using Nat.div_add_mod S D
    have R : S%D<D := Nat.mod_lt S D0
    have Lt (q' : ℕ) (h : q'<S/D) : q'*D+r<S := by
      have L := Nat.mul_le_mul_right D (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at L
      omega
    have Gt (q' : ℕ) (h : S/D<q') : S≤q'*D+r := by
      have L := Nat.mul_le_mul_right D (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at L
      omega
    rcases lt_trichotomy q (S/D) with L|Z|H
    · exact iff_of_true (Lt q L) (L.trans_le (Nat.le_add_right _ _))
    · subst q
      by_cases B : r<S%D
      · simp only [K,if_pos B,Nat.lt_succ_self,iff_true]
        unfold g
        omega
      · simp only [K,if_neg B,add_zero,lt_irrefl,iff_false]
        unfold g
        omega
    · apply iff_of_false (not_lt_of_ge (Gt q H))
      have P : K≤S/D+1 := by unfold K; split <;> omega
      omega
  have inj : Function.Injective g := by
    intro x y h
    apply Nat.eq_of_mul_eq_mul_right D0
    exact Nat.add_right_cancel h
  have hg (q : ℕ) : g q%D=r := by
    unfold g
    rw [Nat.mul_comm q D,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt rD]
  have I : (Finset.range K).image g = (Finset.range S).filter (fun z=>z%D=r) := by
    ext z
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((ltG q).mpr (Finset.mem_range.mp hq)),hg q⟩
    · intro h
      obtain ⟨hs,hm⟩:=Finset.mem_filter.mp h
      have eq : g (z/D)=z := by
        unfold g
        rw [←hm]
        simpa only [Nat.mul_comm] using Nat.div_add_mod z D
      exact Finset.mem_image.mpr ⟨z/D,
        Finset.mem_range.mpr ((ltG _).mp (eq.symm ▸ Finset.mem_range.mp hs)),eq⟩
  rw [←I,Finset.card_image_of_injective _ inj,Finset.card_range]

#print axioms capacity_ticket_arc_card
#print axioms capacity_ticket_vertical_count
end FKS
