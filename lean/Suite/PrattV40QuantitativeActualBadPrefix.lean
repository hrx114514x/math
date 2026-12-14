import Suite.PrattV40QuantitativeHistoryEntropy
import Suite.PrattV40QuantitativeHistorySplit

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section
open Classical

/-- All-start bad-prefix probability for the true finite kernel. The
exceptional target vectors may be selected separately for each low state,
without independence between that state and the target coordinates. -/
theorem actual_bad_prefix_probability {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h2 : 2 ∈ P) (T : Finset ℕ) (hT : T ⊆ P) (k : ℕ) (b : Pratt.PrattFKLState P)
    (W : Finset (SmoothHistory P hP k b)) {E : Type*}
    (F : Finset E) (bad : E → Finset (ℕ → ℕ))
    (low : SmoothHistory P hP k b → E) (v : SmoothHistory P hP k b → (ℕ → ℕ))
    (R B : ℝ) (U K : ℕ) (hR : 0 ≤ R) (hF : F.card ≤ U)
    (hbad : ∀ e ∈ F, (bad e).card ≤ K)
    (hB : ((W.image (fun x => Pratt.wordMultiplier (smoothHistoryWord hP k b x))).card : ℝ) ≤ B)
    (hM : ∀ x ∈ W, (∏ p ∈ T, p) ≤ Pratt.wordMultiplier (smoothHistoryWord hP k b x))
    (hRad : ∀ x ∈ W, (supportRadical (Pratt.wordMultiplier (smoothHistoryWord hP k b x)):ℝ) ≤ R)
    (hv : ∀ x ∈ W, ∀ p : P, p.val ∈ T →
      normalizedFKLState (smoothHistoryEndpoint hP k b x) p ≡ v x p.val [MOD p.val]) :
    (∑ x ∈ W.filter (fun x => low x ∈ F ∧ v x ∈ bad (low x)), smoothHistoryWeight hP k b x)
      ≤ (U:ℝ≥0∞) * K * ENNReal.ofReal (2*R*B/(∏ p ∈ T, p : ℕ)) := by
  let A := F.sigma bad
  let bucket := fun e : Σ _ : E, ℕ → ℕ =>
    W.filter (fun x => low x = e.1 ∧ v x = e.2)
  let ρ := smoothHistoryWeight hP k b
  let C := ENNReal.ofReal (2*R*B/(∏ p ∈ T, p : ℕ))
  have hb (e : Σ _ : E, ℕ → ℕ) : (∑ x ∈ bucket e, ρ x) ≤ C := by
    apply smoothHistory_target_entropy hP h2 T hT k b e.2 (bucket e) R B hR
    · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image
        (Finset.filter_subset _ _)))).trans hB
    · intro x hx
      exact hM x (Finset.mem_filter.mp hx).1
    · intro x hx
      exact hRad x (Finset.mem_filter.mp hx).1
    · intro x hx p hp
      rw [← (Finset.mem_filter.mp hx).2.2]
      exact hv x (Finset.mem_filter.mp hx).1 p hp
  have hEq : W.filter (fun x => low x ∈ F ∧ v x ∈ bad (low x)) = A.biUnion bucket := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,he,hv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr ⟨⟨low x,v x⟩,Finset.mem_sigma.mpr ⟨he,hv⟩,
        Finset.mem_filter.mpr ⟨hx,rfl,rfl⟩⟩
    · intro hx
      obtain ⟨⟨e,u⟩,he,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨he,hu⟩ := Finset.mem_sigma.mp he
      obtain ⟨hx,hl,hv⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,by simpa [hl] using he, by simpa [hl,hv] using hu⟩
  have hA : A.card ≤ U*K := by
    rw [Finset.card_sigma]
    exact (Finset.sum_le_sum hbad).trans (by simpa using Nat.mul_le_mul_right K hF)
  rw [hEq]
  calc
    _ ≤ ∑ e ∈ A, ∑ x ∈ bucket e, ρ x :=
      le_of_eq (Finset.sum_biUnion (by
        intro i _ j _ hij
        apply Finset.disjoint_left.mpr
        intro x hi hj
        apply hij
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        exact Sigma.ext (hi'.1.symm.trans hj'.1) (heq_of_eq (hi'.2.symm.trans hj'.2))))
    _ ≤ ∑ _e ∈ A, C := Finset.sum_le_sum (fun e _ => hb e)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul]
      exact mul_le_mul_right' (Nat.cast_le.mpr hA) C

#print axioms actual_bad_prefix_probability
end
end QuantitativePratt
