import Suite.PrattV40QuantitativeVirtualHistory
import Suite.PrattV40QuantitativeHistoryEntropy
import Suite.PrattV40QuantitativeVirtualTrace

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section

theorem smoothHistoryStates_last {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    (smoothHistoryStates hP n b t).getLast? = some (smoothHistoryEndpoint hP n b t) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    change (b :: smoothHistoryStates hP n (smoothChoiceNext t.1) t.2).getLast? =
      some (smoothHistoryEndpoint hP n (smoothChoiceNext t.1) t.2)
    rw [List.getLast?_cons, ih]
    rfl

theorem smoothHistories_eq_of_low_record {P L : Finset ℕ} (hLP : L ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (b : Pratt.PrattFKLState P)
    (s t : SmoothHistory P hP n b)
    (hLow : ∀ m ∈ smoothHistoryWord hP n b s, ∀ p, p.Prime → p ∣ m → p ∈ L)
    (hw : smoothHistoryWord hP n b s = smoothHistoryWord hP n b t)
    (ht : (smoothHistoryStates hP n b s).map (restrictFKLState hLP) =
      (smoothHistoryStates hP n b t).map (restrictFKLState hLP)) : s = t := by
  have hlast := congrArg List.getLast? ht
  simp only [List.getLast?_map,smoothHistoryStates_last,Option.map_some,Option.some.injEq] at hlast
  change some (restrictFKLState hLP (smoothHistoryEndpoint hP n b s)) =
    some (restrictFKLState hLP (smoothHistoryEndpoint hP n b t)) at hlast
  have hlast' := Option.some.inj hlast
  have ht1 := smoothHistory_normalizedTrace hP n b s
  have ht2 := smoothHistory_normalizedTrace hP n b t
  rw [← hw] at ht2
  have hh1 : ((smoothHistoryStates hP n b s).map normalizedFKLState).head? = some (normalizedFKLState b) := by
    rw [List.head?_map,smoothHistoryStates_head]
    rfl
  have hh2 : ((smoothHistoryStates hP n b t).map normalizedFKLState).head? = some (normalizedFKLState b) := by
    rw [List.head?_map,smoothHistoryStates_head]
    rfl
  have hno (p : P) (hp : p.val ∉ L) : ¬p.val ∣ Pratt.wordMultiplier (smoothHistoryWord hP n b s) := by
    have hprime := hP p.val p.property
    have aux (w : List ℕ) (h : ∀ m ∈ w, ¬p.val ∣ m) : ¬p.val ∣ Pratt.wordMultiplier w := by
      induction w with
      | nil => simpa only [Pratt.wordMultiplier_nil] using hprime.not_dvd_one
      | cons m w ih =>
        rw [Pratt.wordMultiplier_cons, hprime.dvd_mul]
        exact not_or.mpr ⟨h m (List.mem_cons_self ..), ih
          (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩
    exact aux _ (fun m hm hd => hp (hLow m hm p.val hprime hd))
  have hpEnd : projectPrimeState hLP (normalizedFKLState (smoothHistoryEndpoint hP n b s)) =
      projectPrimeState hLP (normalizedFKLState (smoothHistoryEndpoint hP n b t)) :=
    congrArg (normalizedFKLState (P := L)) hlast'
  have he := low_endpoint_injective_fixed_start_word hLP (fun p => hP p.val p.property)
    (normalizedFKLState b) (smoothHistoryWord hP n b s) hno ht1 ht2 hh1 hh2
    (fun p => (normalizedFKLState_bounds hP (smoothHistoryEndpoint hP n b s) p).2)
    (fun p => (normalizedFKLState_bounds hP (smoothHistoryEndpoint hP n b t) p).2) hpEnd
  have hs := trace_of_word_endpoint_unique ht1 (he.symm ▸ ht2)
  exact smoothHistoryEncoding_injective hP n b (Prod.ext hw (Prod.ext he hs))

/-- The actual virtual coupling: any finite source event of low-only
histories projects injectively, with the exact same path weights, into
the specified event of the genuine virtual process. -/
theorem actual_virtual_event_mass_bound {P L : Finset ℕ} (hLP : L ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ L, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P)
    (X : Finset (SmoothHistory P hP n b))
    (Y : Finset (SmoothHistory L hL n (restrictFKLState hLP b)))
    (hLow : ∀ t ∈ X, ∀ m ∈ smoothHistoryWord hP n b t, ∀ p, p.Prime → p ∣ m → p ∈ L)
    (hY : ∀ t ∈ X, ∀ u : SmoothHistory L hL n (restrictFKLState hLP b),
      smoothHistoryWord hL n (restrictFKLState hLP b) u = smoothHistoryWord hP n b t →
      smoothHistoryStates hL n (restrictFKLState hLP b) u =
        (smoothHistoryStates hP n b t).map (restrictFKLState hLP) → u ∈ Y) :
    (∑ t ∈ X, smoothHistoryWeight hP n b t) ≤
      ∑ u ∈ Y, smoothHistoryWeight hL n (restrictFKLState hLP b) u := by
  classical
  let pr (t : X) := (smoothHistory_actual_virtual_projection hLP hP hL n b t.val (hLow t.val t.property)).choose
  have hpr (t : X) :
      smoothHistoryWord hL n (restrictFKLState hLP b) (pr t) = smoothHistoryWord hP n b t.val ∧
      smoothHistoryStates hL n (restrictFKLState hLP b) (pr t) =
        (smoothHistoryStates hP n b t.val).map (restrictFKLState hLP) := (smoothHistory_actual_virtual_projection hLP hP hL n b t.val (hLow t.val t.property)).choose_spec
  have hI : Function.Injective pr := by
    intro s t h
    apply Subtype.ext
    apply smoothHistories_eq_of_low_record hLP hP n b s.val t.val (hLow s.val s.property)
    · have ht := (hpr t).1
      rw [← h] at ht
      exact (hpr s).1.symm.trans ht
    · have ht := (hpr t).2
      rw [← h] at ht
      exact (hpr s).2.symm.trans ht
  have hs : (Finset.univ : Finset X).image pr ⊆ Y := by
    intro u hu
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
    exact hY t.val t.property (pr t) (hpr t).1 (hpr t).2
  calc
    _ = ∑ t : X, smoothHistoryWeight hP n b t.val :=
      (Finset.sum_coe_sort X (smoothHistoryWeight hP n b)).symm
    _ = ∑ t : X, smoothHistoryWeight hL n (restrictFKLState hLP b) (pr t) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [smoothHistoryWeight_eq_reciprocal, smoothHistoryWeight_eq_reciprocal, (hpr t).1]
    _ = ∑ u ∈ (Finset.univ : Finset X).image pr,
      smoothHistoryWeight hL n (restrictFKLState hLP b) u := by
      rw [Finset.sum_image (fun _ _ _ _ h => hI h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset hs

#print axioms smoothHistoryStates_last
#print axioms smoothHistories_eq_of_low_record
#print axioms actual_virtual_event_mass_bound
end
end QuantitativePratt
