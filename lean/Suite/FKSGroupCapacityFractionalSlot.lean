import Suite.FKSGroupCapacitySlots

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E]

theorem placedSlotLoad_successor (x : E→ℝ) (T : Finset E) {r : ℕ}
    (φ : ↥T→Fin r) (j : Fin r) :
    placedSlotLoad x T (fun e => (φ e).succ) j.succ=placedSlotLoad x T φ j := by
  unfold placedSlotLoad
  apply Finset.sum_congr rfl
  intro e _
  simp

theorem placedSlotLoad_successor_zero (x : E→ℝ) (T : Finset E) {r : ℕ}
    (φ : ↥T→Fin r) :
    placedSlotLoad x T (fun e => (φ e).succ) 0=0 := by
  simp [placedSlotLoad]

theorem placedSlotLoad_relabel (x : E→ℝ) (T : Finset E) {r : ℕ}
    (φ : ↥T→Fin r) (perm : Equiv.Perm (Fin r)) (j : Fin r) :
    placedSlotLoad x T (fun e => perm (φ e)) (perm j)=placedSlotLoad x T φ j := by
  unfold placedSlotLoad
  apply Finset.sum_congr rfl
  intro e _
  simp

theorem placedSlotLoad_one (x : E→ℝ) (T : Finset E) (φ : ↥T→Fin 1) (j : Fin 1) :
    placedSlotLoad x T φ j=∑ e∈T,x e := by
  unfold placedSlotLoad
  simp only [Subsingleton.elim (φ _) j,if_pos rfl]
  exact (Finset.sum_subtype T (fun _ => Iff.rfl) x).symm

/-- This is the exact packing arithmetic for B unit slots and one
special slot with limit u≤1. The construction is unsplit. -/
theorem paired_jobs_to_fractional_slot (x : E→ℝ) (T : Finset E) (B : ℕ) (u : ℝ)
    (hx : ∀ e∈T, 0≤x e ∧ x e≤1) (hu : 0≤u) (hu' : u≤1)
    (e : E) (he : e∈T)
    (H : x e+2*(∑ f∈T.erase e,x f)≤(B:ℝ)+u) :
    ∃ place : ↥T→Fin (B+1),
      placedSlotLoad x T place 0≤u ∧ ∀ j : Fin B,placedSlotLoad x T place j.succ≤1 := by
  classical
  have Htail : 0≤∑ f∈T.erase e,x f :=
    Finset.sum_nonneg (fun d hd => (hx d (Finset.mem_erase.mp hd).2).1)
  have Hsum := Finset.sum_erase_add T x he
  by_cases hB : B=0
  · subst B
    refine ⟨fun _ => 0,?_,fun j => Fin.elim0 j⟩
    rw [placedSlotLoad_one]
    push_cast at H
    linarith only [H,Htail,Hsum]
  by_cases hB₁ : B=1
  · subst B
    by_cases Hfit : (∑ f∈T,x f)≤1
    · let φ : ↥T→Fin 1 := fun _ => 0
      refine ⟨fun f => (φ f).succ,?_,fun j => ?_⟩
      · rw [placedSlotLoad_successor_zero]
        exact hu
      · rw [placedSlotLoad_successor,placedSlotLoad_one]
        exact Hfit
    · let φ : ↥(T.erase e)→Fin 1 := fun _ => 0
      let p := extendSlotHead T e φ
      let swap := Equiv.swap (0 : Fin 2) ((0 : Fin 1).succ)
      refine ⟨fun z => swap (p z),?_,fun j => ?_⟩
      · have Hswap : swap ((0 : Fin 1).succ)=0 := Equiv.swap_apply_right _ _
        rw [← Hswap,placedSlotLoad_relabel]
        change placedSlotLoad x T (extendSlotHead T e φ) ((0 : Fin 1).succ)≤u
        rw [extendSlotHead_succ,placedSlotLoad_one]
        push_cast at H
        linarith only [H,Hsum,Hfit]
      · have Hj : j=0 := Subsingleton.elim _ _
        subst j
        have Hswap : swap 0=(0 : Fin 1).succ := Equiv.swap_apply_left _ _
        rw [← Hswap,placedSlotLoad_relabel]
        exact (extendSlotHead_zero x T e he φ).trans_le (hx e he).2
  have hB₂ : 2≤B := by omega
  by_cases Hfit : x e≤u
  · have Hceil : (∑ f∈T.erase e,x f)≤((B+1:ℕ):ℝ)/2 := by
      push_cast
      linarith only [H,hu',(hx e he).1]
    obtain ⟨label,hp,hcount⟩ := unit_packing_half_total (T.erase e) x
      (fun d hd => (hx d (Finset.mem_erase.mp hd).2).2) (B+1) (by omega) Hceil
    obtain ⟨φ,hφ⟩ := unitPacking_into_slots x (T.erase e) B label hp (by omega)
    refine ⟨extendSlotHead T e φ,?_,?_⟩
    · simpa [extendSlotHead_zero x T e he φ] using Hfit
    · intro j
      simpa [extendSlotHead_succ] using hφ j
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB
    have Hceil : (∑ f∈T.erase e,x f)≤((r+1:ℕ):ℝ)/2 := by linarith only [H,Hfit]
    obtain ⟨label,hp,hcount⟩ := unit_packing_half_total (T.erase e) x
      (fun d hd => (hx d (Finset.mem_erase.mp hd).2).2) (r+1) hB₂ Hceil
    obtain ⟨φ,hφ⟩ := unitPacking_into_slots x (T.erase e) r label hp (by omega)
    let p := extendSlotHead T e φ
    refine ⟨fun z => (p z).succ,?_,?_⟩
    · rw [placedSlotLoad_successor_zero]; exact hu
    · intro j
      rw [placedSlotLoad_successor]
      refine Fin.cases ?_ (fun j => ?_) j
      · exact (extendSlotHead_zero x T e he φ).trans_le (hx e he).2
      · simpa [p,extendSlotHead_succ] using hφ j

#print axioms paired_jobs_to_fractional_slot
end
end FKS
