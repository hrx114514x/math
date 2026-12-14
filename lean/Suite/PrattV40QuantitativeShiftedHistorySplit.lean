import Suite.PrattV40QuantitativeShiftedFiniteHistory

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

/-- Exact decomposition of the source's finite actual path space into a
prefix and a history starting from its genuine terminal state. -/
def splitShiftHistory {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) →
      ShiftHistory P S hP (m+n) b ≃ Σ u : ShiftHistory P S hP n b,
        ShiftHistory P S hP m (shiftHistoryEndpoint hP n b u)
  | 0, _ =>
    { toFun := fun t => ⟨PUnit.unit,t⟩
      invFun := fun s => s.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟩,r⟩; rfl }
  | n+1, b =>
    (Equiv.sigmaCongrRight (fun u : ShiftChoice P S hP b =>
      splitShiftHistory hP m n (shiftChoiceNext u))).trans
        (Equiv.sigmaAssoc (fun (u : ShiftChoice P S hP b)
          (r : ShiftHistory P S hP n (shiftChoiceNext u)) =>
            ShiftHistory P S hP m (shiftHistoryEndpoint hP n (shiftChoiceNext u) r))).symm

theorem splitShiftHistory_word_append {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P) (x : ShiftHistory P S hP (m+k) b) :
    let q := splitShiftHistory hP m k b x
    shiftHistoryWord hP (m+k) b x = shiftHistoryWord hP k b q.1 ++
      shiftHistoryWord hP m (shiftHistoryEndpoint hP k b q.1) q.2 := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    obtain ⟨u,t⟩ := x
    let q := splitShiftHistory hP m k (shiftChoiceNext u) t
    change u.1.val :: shiftHistoryWord hP (m+k) (shiftChoiceNext u) t =
      u.1.val :: (shiftHistoryWord hP k (shiftChoiceNext u) q.1 ++
        shiftHistoryWord hP m (shiftHistoryEndpoint hP k (shiftChoiceNext u) q.1) q.2)
    exact congrArg (List.cons (u.1.val)) (ih _ t)


theorem shiftWordWeight_append (s : ℝ) (L K : List ℕ) :
    shiftWordWeight s (L++K)=shiftWordWeight s L * shiftWordWeight s K := by
  simp [shiftWordWeight]

theorem splitShiftHistory_word_join {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (u : ShiftHistory P S hP k b) (v : ShiftHistory P S hP m (shiftHistoryEndpoint hP k b u)) :
    shiftHistoryWord hP (m+k) b ((splitShiftHistory hP m k b).symm ⟨u,v⟩) =
      shiftHistoryWord hP k b u ++ shiftHistoryWord hP m (shiftHistoryEndpoint hP k b u) v := by
  let f (q : Σ u : ShiftHistory P S hP k b,ShiftHistory P S hP m (shiftHistoryEndpoint hP k b u)) :=
    shiftHistoryWord hP k b q.1 ++ shiftHistoryWord hP m (shiftHistoryEndpoint hP k b q.1) q.2
  exact (splitShiftHistory_word_append hP m k b _).trans
    (congrArg f ((splitShiftHistory hP m k b).apply_symm_apply ⟨u,v⟩))

#print axioms splitShiftHistory_word_join
end
end QuantitativePratt
