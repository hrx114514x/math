import Suite.PrattV40QuantitativeHistoryTrace

namespace QuantitativePratt
noncomputable section

theorem finite_smoothChoices_bounded {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (b : Pratt.PrattFKLState P) (K : ℕ) :
    Finite {u : SmoothChoice P hP b // smoothChoiceMultiplier u ≤ K} := by
  letI (p : P) : Fact p.val.Prime := ⟨hP p.val p.property⟩
  let f (u : {u : SmoothChoice P hP b // smoothChoiceMultiplier u ≤ K}) :
      Fin (K+1) × Pratt.PrattFKLState P :=
    (⟨smoothChoiceMultiplier u.val, Nat.lt_succ_of_le u.property⟩,smoothChoiceNext u.val)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply actual_smoothChoice_multiplier_next_injective
  exact Prod.ext (congrArg (fun v : Fin (K+1) × Pratt.PrattFKLState P => v.1.val) h)
    (congrArg (fun v : Fin (K+1) × Pratt.PrattFKLState P => v.2) h)

/-- The source's log-bounded events really can be represented by finite
subsets of the countable normalized history space. -/
theorem finite_smoothHistories_bounded_entries {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) (K : ℕ) :
    Finite {t : SmoothHistory P hP n b // ∀ m ∈ smoothHistoryWord hP n b t, m ≤ K} := by
  induction n generalizing b with
  | zero =>
    change Finite {t : PUnit // ∀ m ∈ ([] : List ℕ), m ≤ K}
    infer_instance
  | succ n ih =>
    let U := {u : SmoothChoice P hP b // smoothChoiceMultiplier u ≤ K}
    let T (u : U) := {t : SmoothHistory P hP n (smoothChoiceNext u.val) //
      ∀ m ∈ smoothHistoryWord hP n (smoothChoiceNext u.val) t, m ≤ K}
    letI : Finite U := finite_smoothChoices_bounded hP b K
    letI (u : U) : Finite (T u) := ih (smoothChoiceNext u.val)
    let f (z : {t : SmoothHistory P hP (n+1) b // ∀ m ∈ smoothHistoryWord hP (n+1) b t, m ≤ K}) :
        (Σ u : U, T u) :=
      ⟨⟨z.val.1, z.property _ (List.mem_cons_self ..)⟩,
        ⟨z.val.2, fun m hm => z.property m (List.mem_cons_of_mem _ hm)⟩⟩
    apply Finite.of_injective f
    intro x y h
    have hh := congrArg (fun z : Σ u : U, T u => (⟨z.1.val,z.2.val⟩ : SmoothHistory P hP (n+1) b)) h
    apply Subtype.ext
    exact hh

theorem smoothHistoryWord_all_ge_two {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h2 : 2 ∈ P) (n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    ∀ m ∈ smoothHistoryWord hP n b t, 2 ≤ m := by
  induction n generalizing b with
  | zero => simp [smoothHistoryWord]
  | succ n ih =>
    intro m hm
    rcases List.mem_cons.mp hm with e | h
    · rw [e]
      exact smoothChoice_multiplier_ge_two h2 t.1
    · exact ih (smoothChoiceNext t.1) t.2 m h

theorem finite_smoothHistories_bounded_product {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h2 : 2 ∈ P) (n : ℕ) (b : Pratt.PrattFKLState P) (K : ℕ) :
    Set.Finite {t : SmoothHistory P hP n b |
      Pratt.wordMultiplier (smoothHistoryWord hP n b t) ≤ K} := by
  let U := {t : SmoothHistory P hP n b // ∀ m ∈ smoothHistoryWord hP n b t, m ≤ K}
  letI : Finite U := finite_smoothHistories_bounded_entries hP n b K
  have hsub {t : SmoothHistory P hP n b}
      (ht : Pratt.wordMultiplier (smoothHistoryWord hP n b t) ≤ K) :
      ∀ m ∈ smoothHistoryWord hP n b t, m ≤ K := by
    intro m hm
    have aux (u : List ℕ) (hu : ∀ a ∈ u, 0 < a) : 0 < u.prod := by
      induction u with
      | nil => simp
      | cons c u ih =>
        exact Nat.mul_pos (hu c (by simp)) (ih (fun a ha => hu a (List.mem_cons_of_mem _ ha)))
    have hp : 0 < (smoothHistoryWord hP n b t).prod := aux _ (fun a ha =>
      (by decide : (0:ℕ)<2).trans_le (smoothHistoryWord_all_ge_two hP h2 n b t a ha))
    exact (Nat.le_of_dvd hp (List.dvd_prod hm)).trans ht
  change Finite {t : SmoothHistory P hP n b //
      Pratt.wordMultiplier (smoothHistoryWord hP n b t) ≤ K}
  exact Finite.of_injective (fun t => (⟨t.val,hsub t.property⟩ : U))
      (fun x y e => Subtype.ext (congrArg (fun (z : U) => z.val) e))

/-- Whole actual histories are distinguished by their multiplier words
and residue state lists, with no extra hidden realization multiplicity. -/
theorem smoothHistory_word_states_injective {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) :
    Function.Injective (fun t : SmoothHistory P hP n b =>
      (smoothHistoryWord hP n b t, smoothHistoryStates hP n b t)) := by
  induction n generalizing b with
  | zero =>
    letI : Subsingleton (SmoothHistory P hP 0 b) := by change Subsingleton PUnit; infer_instance
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro t t' he
    obtain ⟨u,q⟩ := t
    obtain ⟨u',q'⟩ := t'
    have hw := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    change smoothChoiceMultiplier u::smoothHistoryWord hP n (smoothChoiceNext u) q =
      smoothChoiceMultiplier u'::smoothHistoryWord hP n (smoothChoiceNext u') q' at hw
    change b::smoothHistoryStates hP n (smoothChoiceNext u) q =
      b::smoothHistoryStates hP n (smoothChoiceNext u') q' at hs
    have ht := (List.cons.inj hs).2
    have hNext := congrArg List.head? ht
    rw [smoothHistoryStates_head, smoothHistoryStates_head] at hNext
    have hu : u = u' := actual_smoothChoice_multiplier_next_injective
      (Prod.ext (List.cons.inj hw).1 (Option.some.inj hNext))
    subst u'
    have htail : q = q' := ih (smoothChoiceNext u) (Prod.ext (List.cons.inj hw).2 ht)
    subst q'
    rfl

#print axioms smoothHistory_word_states_injective

#print axioms finite_smoothHistories_bounded_entries
#print axioms finite_smoothHistories_bounded_product
end
end QuantitativePratt
