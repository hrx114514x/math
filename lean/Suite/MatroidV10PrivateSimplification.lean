import Suite.MatroidV10MinimalCritical
import Suite.MatroidV10Slots

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [Fintype E] [DecidableEq E]

def OriginalParallelSlot (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (c : C) :=
  Quotient (contractedParallel (r c) ∅ (hr.mono c) (hr.submod c))

def originalParallelSlot (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (c : C) (e : E) :
    OriginalParallelSlot r hr c :=
  Quotient.mk _ ⟨e,by simp [hr.zero c,hr.singleton c]⟩

instance (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (c : C) :
    Finite (OriginalParallelSlot r hr c) := by unfold OriginalParallelSlot; infer_instance

theorem original_parallel_slot_surjective (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (c : C) : Function.Surjective (originalParallelSlot r hr c) := by
  intro s
  obtain ⟨e,rfl⟩ := Quotient.exists_rep s
  exact ⟨e.val,congrArg (Quotient.mk _) (Subtype.ext rfl)⟩

theorem original_parallel_slot_eq_iff (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (c : C) (e f : E) :
    originalParallelSlot r hr c e=originalParallelSlot r hr c f ↔ r c {e,f}≤1 := by
  unfold originalParallelSlot
  have h := contracted_slots_eq_iff (r c) ∅ (hr.mono c) (hr.submod c)
    ⟨e,by simp [hr.zero c,hr.singleton c]⟩ ⟨f,by simp [hr.zero c,hr.singleton c]⟩
  simpa only [hr.zero c,zero_add] using h

/-- Ranks are unchanged by replacing duplicate parallel labels with a
    chosen representative. The equality holds for every finite trace. -/
theorem original_slot_representatives_preserve_rank
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (c : C)
    (chooseRep : OriginalParallelSlot r hr c → E)
    (hRep : ∀ j, originalParallelSlot r hr c (chooseRep j)=j)
    (A : Finset E) :
    r c A=r c (A.image (fun e => chooseRep (originalParallelSlot r hr c e))) := by
  classical
  let f (e : E) := chooseRep (originalParallelSlot r hr c e)
  have hp (e : E) : r c {e,f e}≤1 :=
    (original_parallel_slot_eq_iff r hr c e (f e)).mp (hRep _).symm
  have H (U : Finset E) : ∀ T : Finset E, r c (U∪T)=r c (U.image f∪T) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert e U he ih =>
      intro T
      have h1 : insert e U ∪ T=insert e (U∪T) := by ext v; simp [or_assoc]
      have h2 : insert (f e) (U.image f) ∪ T=U.image f∪insert (f e) T := by
        ext v; simp only [Finset.mem_union,Finset.mem_insert]; tauto
      have h3 : insert (f e) (U∪T)=U∪insert (f e) T := by
        ext v; simp only [Finset.mem_union,Finset.mem_insert]; tauto
      rw [h1,Finset.image_insert,h2,← ih,← h3]
      exact parallel_insert_rank_eq (r c) (hr.mono c) (hr.submod c)
        e (f e) (hr.singleton c e) (hr.singleton c _) (hp e) (U∪T)
  simpa [f] using H A ∅

#print axioms original_parallel_slot_eq_iff
#print axioms original_slot_representatives_preserve_rank
end
end MatroidBounds
