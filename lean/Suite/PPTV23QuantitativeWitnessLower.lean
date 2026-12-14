import Suite.PPTV23QuantitativeCounts

namespace LeanSuite.PPTSlot
open scoped BigOperators

/-- A physical retained tensor block cannot have smaller dimension than the full
128-slot carrier. Padding and taking the disjoint union of clock blocks never
removes this witness. -/
theorem retained_tensor_dimension_lower {m : ℕ} (H : Fin (m+1)→Type)
    [∀ i,Fintype (H i)] (k : Fin (m+1)) (A : Type) [Fintype A]
    (embed : (Fin 128 → A) ↪ H k) :
    (Fintype.card A)^128 ≤ Fintype.card (Σ i,H i) := by
  rw [← constantSlot_tensor_party_count]
  exact Fintype.card_le_of_injective
    (fun s => (⟨k,embed s⟩ : Σ i,H i))
    (fun _ _ h => embed.injective (heq_iff_eq.mp ((Sigma.mk.inj_iff.mp h).2)))

/-- Repeated actual retained 128-fold tensor blocks give an explicit tower of
cardinal lower bounds for the witness dimension, not a universal lower bound
on the dimension needed by every channel family. -/
theorem retained_tensor_iterations_lower (d : ℕ→ℕ)
    (step : ∀ j,(d j)^128≤d (j+1)) (m : ℕ) :
    (d 0)^(128^m) ≤ d m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_mul]
    exact (Nat.pow_le_pow_left ih _).trans (step m)

#print axioms retained_tensor_dimension_lower
#print axioms retained_tensor_iterations_lower
end LeanSuite.PPTSlot
