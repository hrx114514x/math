import Suite.PrattV40QuantitativeHistorySplit

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- Any finite restriction of future paths costs at most the mass of its
actual prefix image. The prefix may itself be a two-observation cylinder. -/
theorem actual_history_prefix_image_mass {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (m k : ℕ) (b : Pratt.PrattFKLState P)
    (X : Finset (SmoothHistory P hP (m+k) b)) :
    let f := fun t => (splitSmoothHistory hP m k b t).1
    (∑ x ∈ X, smoothHistoryWeight hP (m+k) b x) ≤
      ∑ t ∈ X.image f, smoothHistoryWeight hP k b t := by
  classical
  intro f
  let Z := X.image f
  let A := Σ t : SmoothHistory P hP k b,
    SmoothHistory P hP m (smoothHistoryEndpoint hP k b t)
  let S : Finset A := X.image (splitSmoothHistory hP m k b)
  let Y (u : SmoothHistory P hP k b) : Finset
      (SmoothHistory P hP m (smoothHistoryEndpoint hP k b u)) :=
    (S.filter (fun x => x.1 = u)).attach.image
      (fun x : (S.filter (fun x : A => x.1 = u)) => (Finset.mem_filter.mp x.property).2 ▸ x.val.2)
  have hh : X.image (splitSmoothHistory hP m k b) ⊆ Z.sigma Y := by
    intro u hu
    refine Finset.mem_sigma.mpr ⟨?_,?_⟩
    · obtain ⟨t,ht,hut⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨t,ht,congrArg Sigma.fst hut⟩
    · apply Finset.mem_image.mpr
      exact ⟨⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩,Finset.mem_attach _ _,rfl⟩
  let w (u : Σ t : SmoothHistory P hP k b,
    SmoothHistory P hP m (smoothHistoryEndpoint hP k b t)) :=
    smoothHistoryWeight hP (m+k) b ((splitSmoothHistory hP m k b).symm u)
  calc
    _ = ∑ u ∈ X.image (splitSmoothHistory hP m k b), w u := by
      rw [Finset.sum_image (fun _ _ _ _ h => (splitSmoothHistory hP m k b).injective h)]
      apply Finset.sum_congr rfl
      intro x _
      simp [w]
    _ ≤ ∑ u ∈ Z.sigma Y, w u := Finset.sum_le_sum_of_subset hh
    _ = ∑ t ∈ Z, ∑ u ∈ Y t,
      smoothHistoryWeight hP (m+k) b ((splitSmoothHistory hP m k b).symm ⟨t,u⟩) := by
      rw [Finset.sum_sigma]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      exact (ENNReal.sum_le_tsum _).trans_eq (smoothHistory_cylinder_probability hP m k b t)

theorem actual_history_prefix_image_real_mass {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (m k : ℕ) (b : Pratt.PrattFKLState P)
    (X : Finset (SmoothHistory P hP (m+k) b)) :
    let f := fun t => (splitSmoothHistory hP m k b t).1
    (∑ x ∈ X, (smoothHistoryWeight hP (m+k) b x).toReal) ≤
      ∑ t ∈ X.image f, (smoothHistoryWeight hP k b t).toReal := by
  classical
  intro f
  have he (n : ℕ) (t : SmoothHistory P hP n b) : smoothHistoryWeight hP n b t ≠ ⊤ := by
    rw [smoothHistoryWeight_eq_reciprocal]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.toReal_sum (fun x _ => he _ x), ← ENNReal.toReal_sum (fun t _ => he _ t)]
  apply ENNReal.toReal_mono
  · apply ne_of_lt (lt_of_le_of_lt _ ENNReal.one_lt_top)
    exact (ENNReal.sum_le_tsum _).trans_eq (smoothHistoryLaw_total P hP k b)
  · exact actual_history_prefix_image_mass hP m k b X

#print axioms actual_history_prefix_image_mass
#print axioms actual_history_prefix_image_real_mass
end
end QuantitativePratt
