import Suite.MatroidV10OrderedTightChain

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Append the (possibly empty) untight remainder to a tight chain and
    give every label its genuine first-entry block. -/
theorem append_chain_and_partition (x : E → ℝ) (r : Finset E → ℕ)
    (n : ℕ) (P : ℕ → Finset E) (hP₀ : P 0 = ∅) (hMono : Monotone P)
    (hTight : ∀ j, Tight x r (P j)) :
    ∃ (Q : ℕ → Finset E) (part : E → Fin (n+1)),
      Monotone Q ∧ Q 0 = ∅ ∧ Q (n+1) = Finset.univ ∧
      (∀ j, j ≤ n → Q j = P j) ∧ (∀ j, j ≤ n → Tight x r (Q j)) ∧
      (∀ e (b : Fin (n+1)), part e = b ↔ e ∈ Q (b.val+1) \ Q b.val) := by
  classical
  let Q : ℕ → Finset E := fun j => if j ≤ n then P j else Finset.univ
  have hQm : Monotone Q := by
    intro a b hab
    by_cases hb : b ≤ n
    · simpa [Q,hb,hab.trans hb] using hMono hab
    · simp [Q,hb]
  have hQ₀ : Q 0 = ∅ := by simp [Q,hP₀]
  have hQlast : Q (n+1) = Finset.univ := by simp [Q]
  have hEx (e : E) : ∃ j : ℕ, e ∈ Q (j+1) :=
    ⟨n,hQlast ▸ Finset.mem_univ e⟩
  let part (e : E) : Fin (n+1) := ⟨Nat.find (hEx e),Nat.lt_succ_of_le
    (Nat.find_min' (hEx e) (hQlast ▸ Finset.mem_univ e))⟩
  have hOwn (e : E) : e ∈ Q ((part e).val+1) \ Q (part e).val := by
    refine Finset.mem_sdiff.mpr ⟨Nat.find_spec (hEx e),?_⟩
    intro hm
    have hval : 0 < (part e).val := by
      by_contra! h
      have h0 : (part e).val = 0 := by omega
      rw [h0,hQ₀] at hm
      exact Finset.not_mem_empty _ hm
    have hl : (part e).val-1 < Nat.find (hEx e) := by change _ < (part e).val; omega
    apply Nat.find_min (hEx e) hl
    rw [Nat.sub_add_cancel hval]
    exact hm
  refine ⟨Q,part,hQm,hQ₀,hQlast,fun j hj => if_pos hj,fun j hj => ?_,?_⟩
  · simpa [Q,hj] using hTight j
  · intro e b
    constructor
    · rintro rfl
      exact hOwn _
    · intro hb
      apply Fin.ext
      by_contra! h
      have : (part e).val < b.val ∨ b.val < (part e).val := by omega
      rcases this with h₁|h₂
      · have hm := hQm (show (part e).val+1 ≤ b.val by omega) (Finset.mem_sdiff.mp (hOwn e)).1
        exact (Finset.mem_sdiff.mp hb).2 hm
      · have hm := hQm (show b.val+1 ≤ (part e).val by omega) (Finset.mem_sdiff.mp hb).1
        exact (Finset.mem_sdiff.mp (hOwn e)).2 hm

#print axioms append_chain_and_partition
end
end MatroidBounds
