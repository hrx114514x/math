import Suite.MatroidV10ClientClassification

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E B : Type} [DecidableEq E] [Fintype E] [DecidableEq B] [Fintype B]

/-- A true simple summand hits an independent selected set at most once;
    its intersection count is exactly the original closure indicator. -/
theorem simple_slot_hits_iff_blocked
    (part : E → B) (r : B → Finset E → ℕ)
    (R : Finset E → ℕ) (hd : ∀ A, R A = ∑ b : B, r b (A.filter (fun x => part x = b)))
    (hzero : ∀ b, r b ∅ = 0)
    (hmono : ∀ b, ∀ ⦃A F⦄, A ⊆ F → r b A ≤ r b F)
    (hcard : ∀ b F, r b F ≤ F.card)
    (f : E) (S : Finset E) (hS : R S = S.card) (hf : R {f} = 1)
    (hSimple : ∀ F : Finset E, (∀ e ∈ F, part e = part f) → r (part f) F ≤ 1) :
    (((Finset.univ.filter (fun e => part e = part f)) ∩ S).card) =
      if R (insert f S) = R S then 1 else 0 := by
  classical
  let b := part f
  let A := S.filter (fun e => part e = b)
  have hEq : (Finset.univ.filter (fun e => part e = part f)) ∩ S = A := by
    ext e
    simp [A,b,and_comm]
  have hMass : (∑ b : B, (S.filter (fun x => part x = b)).card) = S.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset B) part
  have hLocal (b : B) : r b (S.filter (fun x => part x = b)) =
      (S.filter (fun x => part x = b)).card := by
    apply Nat.le_antisymm (hcard _ _)
    by_contra! hBad
    have hh : (∑ t : B, r t (S.filter (fun x => part x = t))) <
        ∑ t : B, (S.filter (fun x => part x = t)).card :=
      Finset.sum_lt_sum (fun c _ => hcard c _) ⟨b,Finset.mem_univ _,hBad⟩
    rw [hMass, ← hd, hS] at hh
    exact Nat.lt_irrefl _ hh
  have hA : r b A = A.card := hLocal b
  have hIns : r b (insert f A) ≤ 1 := by
    apply hSimple
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | h
    · rfl
    · exact (Finset.mem_filter.mp h).2
  have hF : r b {f} = 1 := by
    rw [direct_sum_same_part_rank part r R hd hzero {f} b (fun g hg => by simpa [b] using Finset.mem_singleton.mp hg ▸ rfl)] at hf
    exact hf
  have hLow : 1 ≤ r b (insert f A) := by
    rw [← hF]
    exact hmono _ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  have hInsert : r b (insert f A) = 1 := Nat.le_antisymm hIns hLow
  have hBase : A.card ≤ 1 := by
    rw [← hA]
    exact (hmono _ (Finset.subset_insert _ _)).trans hIns
  have hBlock : R (insert f S) = R S ↔ r b (insert f A) = r b A := by
    rw [hd,hd,direct_sum_insert_rank_eq_iff]
  rw [hEq]
  by_cases hh : R (insert f S) = R S
  · rw [if_pos hh]
    exact (hA.symm.trans ((hBlock.1 hh).symm.trans hInsert))
  · rw [if_neg hh]
    have ha : A.card ≠ 1 := fun h => hh (hBlock.2 (hInsert.trans (hA.trans h).symm))
    omega

#print axioms simple_slot_hits_iff_blocked
end
end MatroidBounds
