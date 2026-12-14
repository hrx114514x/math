import Suite.PrattV40QuantitativeHistoryTrace

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section

/-- Exact decomposition of the source's finite actual path space into a
prefix and a history starting from its genuine terminal state. -/
def splitSmoothHistory {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) →
      SmoothHistory P hP (m+n) b ≃ Σ u : SmoothHistory P hP n b,
        SmoothHistory P hP m (smoothHistoryEndpoint hP n b u)
  | 0, _ =>
    { toFun := fun t => ⟨PUnit.unit,t⟩
      invFun := fun s => s.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟩,r⟩; rfl }
  | n+1, b =>
    (Equiv.sigmaCongrRight (fun u : SmoothChoice P hP b =>
      splitSmoothHistory hP m n (smoothChoiceNext u))).trans
        (Equiv.sigmaAssoc (fun (u : SmoothChoice P hP b)
          (r : SmoothHistory P hP n (smoothChoiceNext u)) =>
            SmoothHistory P hP m (smoothHistoryEndpoint hP n (smoothChoiceNext u) r))).symm

theorem splitSmoothHistory_weight_mul {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP (m+n) b) :
    let q := splitSmoothHistory hP m n b t
    smoothHistoryWeight hP (m+n) b t = smoothHistoryWeight hP n b q.1 *
      smoothHistoryWeight hP m (smoothHistoryEndpoint hP n b q.1) q.2 := by
  induction n generalizing b with
  | zero =>
    dsimp [splitSmoothHistory,smoothHistoryWeight,smoothHistoryEndpoint]
    simp
  | succ n ih =>
    obtain ⟨u,t⟩ := t
    have h := ih (smoothChoiceNext u) t
    let q := splitSmoothHistory hP m n (smoothChoiceNext u) t
    change smoothChoiceWeight u * smoothHistoryWeight hP (m+n) (smoothChoiceNext u) t =
      (smoothChoiceWeight u * smoothHistoryWeight hP n (smoothChoiceNext u) q.1) *
        smoothHistoryWeight hP m (smoothHistoryEndpoint hP n (smoothChoiceNext u) q.1) q.2
    rw [h,mul_assoc]

/-- True cylinder probability: summing all future paths attached to the
fixed actual prefix leaves exactly the probability of that prefix. -/
theorem smoothHistory_cylinder_probability {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m n : ℕ) (b : Pratt.PrattFKLState P) (u : SmoothHistory P hP n b) :
    (∑' t : SmoothHistory P hP m (smoothHistoryEndpoint hP n b u),
      smoothHistoryWeight hP (m+n) b ((splitSmoothHistory hP m n b).symm ⟨u,t⟩)) =
      smoothHistoryWeight hP n b u := by
  have h (t : SmoothHistory P hP m (smoothHistoryEndpoint hP n b u)) :
      smoothHistoryWeight hP (m+n) b ((splitSmoothHistory hP m n b).symm ⟨u,t⟩) =
        smoothHistoryWeight hP n b u *
          smoothHistoryWeight hP m (smoothHistoryEndpoint hP n b u) t := by
    let f (q : Σ u : SmoothHistory P hP n b,
      SmoothHistory P hP m (smoothHistoryEndpoint hP n b u)) :=
      smoothHistoryWeight hP n b q.1 *
        smoothHistoryWeight hP m (smoothHistoryEndpoint hP n b q.1) q.2
    exact (splitSmoothHistory_weight_mul hP m n b ((splitSmoothHistory hP m n b).symm ⟨u,t⟩)).trans
      (congrArg f ((splitSmoothHistory hP m n b).apply_symm_apply ⟨u,t⟩))
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, smoothHistoryLaw_total, mul_one]

/-- Imposing the remaining virtual light event can only decrease a
two-observation cylinder's weight. This uses the real normalized kernel. -/
theorem smoothHistory_restricted_cylinder_probability {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m n : ℕ) (b : Pratt.PrattFKLState P) (u : SmoothHistory P hP n b)
    (G : SmoothHistory P hP m (smoothHistoryEndpoint hP n b u) → Prop) [DecidablePred G] :
    (∑' t : SmoothHistory P hP m (smoothHistoryEndpoint hP n b u),
      if G t then smoothHistoryWeight hP (m+n) b ((splitSmoothHistory hP m n b).symm ⟨u,t⟩)
      else 0) ≤ smoothHistoryWeight hP n b u := by
  rw [← smoothHistory_cylinder_probability hP m n b u]
  exact ENNReal.tsum_le_tsum (fun t => by split_ifs <;> simp)

#print axioms splitSmoothHistory_weight_mul
#print axioms smoothHistory_cylinder_probability
#print axioms smoothHistory_restricted_cylinder_probability
end
end QuantitativePratt
