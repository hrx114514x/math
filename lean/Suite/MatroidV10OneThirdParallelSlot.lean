import Suite.MatroidV10OneThirdSlotHit
import Suite.MatroidV10OneThirdPairFeasible

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype B]

/-- For an actual simple pivot, occupying its original color slot is
    equivalent to real parallelism in that color. -/
theorem simple_fiber_iff_real_parallel
    (part : E → B) (r : B → Finset E → ℕ)
    (R : Finset E → ℕ) (hd : ∀ A, R A = ∑ b : B, r b (A.filter (fun x => part x = b)))
    (hzero : ∀ b, r b ∅ = 0) (hSingle : ∀ e, R {e} = 1)
    (f e : E) (hSimple : ∀ F : Finset E, (∀ z ∈ F, part z = part f) → r (part f) F ≤ 1) :
    part e = part f ↔ realParallel R f e := by
  classical
  constructor
  · intro h
    refine ⟨hSingle f,hSingle e,?_⟩
    have hP (a : E) (ha : a ∈ ({f,e} : Finset E)) : part a = part f := by
      rcases Finset.mem_insert.mp ha with rfl | hh
      · rfl
      · rwa [Finset.mem_singleton.mp hh]
    rw [direct_sum_same_part_rank part r R hd hzero {f,e} (part f) hP]
    exact hSimple _ hP
  · intro h
    apply Classical.byContradiction
    intro hne
    have hf : r (part f) {f} = 1 := by
      rw [← direct_sum_same_part_rank part r R hd hzero {f} (part f)]
      · exact hSingle f
      · intro a ha
        rw [Finset.mem_singleton.mp ha]
    have he : r (part e) {e} = 1 := by
      rw [← direct_sum_same_part_rank part r R hd hzero {e} (part e)]
      · exact hSingle e
      · intro a ha
        rw [Finset.mem_singleton.mp ha]
    have hF : (({f,e} : Finset E).filter fun a => part a=part f) = {f} := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      by_cases hh : a=e
      · subst a
        simp [hne,show e ≠ f from fun h => hne (congrArg part h)]
      · simp [hh]
        intro h
        exact congrArg part h
    have hE : (({f,e} : Finset E).filter fun a => part a=part e) = {e} := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      by_cases hh : a=f
      · subst a
        simp [Ne.symm hne,show f ≠ e from fun h => hne (congrArg part h.symm)]
      · simp [hh]
        intro h
        rw [h]
    have hSum : (∑ b ∈ ({part e,part f} : Finset B), r b (({f,e} : Finset E).filter fun a => part a=b)) = 2 := by
      rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,hE,hF,he,hf]
    have hRank : 2 ≤ R {f,e} := by
      rw [hd,← hSum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hUp := h.2.2
    omega

#print axioms simple_fiber_iff_real_parallel
end
end MatroidBounds
