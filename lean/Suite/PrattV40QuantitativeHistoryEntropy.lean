import Suite.PrattV40QuantitativeBoundedHistory
import Suite.PrattV40QuantitativePrefixEntropy

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section

def smoothHistoryEncoding {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ)
    (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    List ℕ × ((P → ℕ) × List (P → ℕ)) :=
  (smoothHistoryWord hP n b t, normalizedFKLState (smoothHistoryEndpoint hP n b t),
    (smoothHistoryStates hP n b t).map normalizedFKLState)

theorem smoothHistoryEncoding_injective {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) : Function.Injective (smoothHistoryEncoding hP n b) := by
  have hi : Function.Injective (normalizedFKLState (P:=P)) := fun _ _ h =>
    (normalizedFKLStateEquiv P hP).injective (Subtype.ext h)
  intro t u h
  apply smoothHistory_word_states_injective hP n b
  exact Prod.ext (congrArg (fun x : List ℕ × ((P → ℕ) × List (P → ℕ)) => x.1) h)
    ((List.map_injective_iff.mpr hi) (congrArg (fun x : List ℕ × ((P → ℕ) × List (P → ℕ)) => x.2.2) h))

theorem smoothHistoryWord_prime_support {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    ∀ m ∈ smoothHistoryWord hP n b t, ∀ p, p.Prime → p ∣ m → p ∈ P := by
  induction n generalizing b with
  | zero => simp [smoothHistoryWord]
  | succ n ih =>
    intro m hm p hp hd
    rcases List.mem_cons.mp hm with h | h
    · subst m
      exact smoothChoice_multiplier_prime_support t.1 p hp hd
    · exact ih (smoothChoiceNext t.1) t.2 m h p hp hd

/-- The manuscript's target-vector entropy bound on real probability
for a finite qualifying family of actual normalized smooth histories. -/
theorem smoothHistory_target_entropy {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (T : Finset ℕ) (hT : T ⊆ P) (n : ℕ) (b : Pratt.PrattFKLState P) (v : ℕ → ℕ)
    (W : Finset (SmoothHistory P hP n b)) (R B : ℝ) (hR : 0 ≤ R)
    (hB : ((W.image (fun x => Pratt.wordMultiplier (smoothHistoryWord hP n b x))).card : ℝ) ≤ B)
    (hM : ∀ x ∈ W, (∏ p ∈ T, p) ≤ Pratt.wordMultiplier (smoothHistoryWord hP n b x))
    (hRad : ∀ x ∈ W, (supportRadical (Pratt.wordMultiplier (smoothHistoryWord hP n b x)):ℝ) ≤ R)
    (hTarget : ∀ x ∈ W, ∀ p : P, p.val ∈ T →
      normalizedFKLState (smoothHistoryEndpoint hP n b x) p ≡ v p.val [MOD p.val]) :
    (∑ x ∈ W, smoothHistoryWeight hP n b x) ≤ ENNReal.ofReal (2*R*B/(∏ p ∈ T, p : ℕ)) := by
  classical
  let X := W.image (smoothHistoryEncoding hP n b)
  have hW := actual_prefix_target_entropy P T (normalizedFKLState b) v X R B hR hP hT
    (by simpa only [X,Finset.image_image,smoothHistoryEncoding] using hB)
    (by intro x hx; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx; exact hM t ht)
    (by intro x hx; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx; exact hRad t ht)
    (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      refine ⟨smoothHistory_normalizedTrace hP n b t, ?_, normalizedFKLState_bounds hP _, ?_, ?_, hTarget t ht⟩
      · change ((smoothHistoryStates hP n b t).map normalizedFKLState).head? = some (normalizedFKLState b)
        simp [List.head?_map, smoothHistoryStates_head]
      · intro z hz p
        obtain ⟨b',_,rfl⟩ := List.mem_map.mp hz
        intro hd
        obtain ⟨hpos,hlt⟩ := normalizedFKLState_bounds hP b' p
        exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)
      · intro m hm
        exact ⟨smoothHistoryWord_all_ge_two hP h2 n b t m hm,
          smoothHistoryWord_prime_support hP n b t m hm⟩)
  have hi := smoothHistoryEncoding_injective hP n b
  rw [show X = W.image (smoothHistoryEncoding hP n b) from rfl,
    Finset.sum_image (fun _ _ _ _ e => hi e)] at hW
  have hEq : (∑ x ∈ W, smoothHistoryWeight hP n b x) =
      ENNReal.ofReal (∑ x ∈ W, (1:ℝ)/Pratt.wordMultiplier (smoothHistoryWord hP n b x)) := by
    simp_rw [smoothHistoryWeight_eq_reciprocal]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rw [hEq]
  exact ENNReal.ofReal_le_ofReal hW

#print axioms smoothHistoryEncoding_injective
#print axioms smoothHistory_target_entropy
end
end QuantitativePratt
