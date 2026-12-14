import Suite.FranklV10LabeledGrid

namespace FranklV10AbsenceFamily
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklV10LabeledGrid FranklPivotPrice
open scoped Classical
noncomputable section
variable {V A : Type*} [Fintype V] [DecidableEq V] [DecidableEq A]

/-- A finite set-valued image and its simultaneous absence profiles carry
exactly the same cardinality, allowing constant-present labels to be omitted. -/
theorem absence_profiles_eq (D Q : Finset A) (v : A → (V → ℕ)) (m : V → ℕ)
    (F : (V → ℕ) → Finset A) (hQD : Q ⊆ D)
    (hF : ∀ x∈grid m,F x⊆D)
    (ha : ∀ x∈grid m,∀ a∈D,a∉F x ↔ a∈Q ∧ x≤v a) :
    ((grid m).image (fun x => Q.filter (fun a => x≤v a))).card =
      ((grid m).image F).card := by
  let P := fun x => Q.filter (fun a => x≤v a)
  have he (x : V → ℕ) (hx : x∈grid m) : D \ P x = F x := by
    ext a
    rw [mem_sdiff]
    by_cases h : a∈D
    · have hh := (ha x hx a h).symm.not
      simp [h,P] at hh ⊢
      exact hh
    · simp [h,show a∉F x from fun hm => h (hF _ hx hm)]
  have hI : Set.InjOn (fun S : Finset A => D \ S) ((grid m).image P) := by
    intro S hs T ht heq
    have hS : S⊆D := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hs
      exact (filter_subset _ _).trans hQD
    have hT : T⊆D := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      exact (filter_subset _ _).trans hQD
    ext a
    by_cases h : a∈D
    · have hmem := congrArg (fun R => a∈R) heq
      simp [mem_sdiff,h] at hmem
      simpa only [not_not] using hmem.not
    · simp [show a∉S from fun hn => h (hS hn),show a∉T from fun hn => h (hT hn)]
  have hmap : ((grid m).image P).image (fun S => D \ S) = (grid m).image F := by
    rw [image_image]
    exact image_congr (fun x hx => he x hx)
  exact (card_image_of_injOn hI).symm.trans (congrArg Finset.card hmap)

theorem grid_absence_family_bound (D Q : Finset A) (v : A → (V → ℕ)) (m : V → ℕ)
    (F : (V → ℕ) → Finset A) (hm : ∀ j,1≤m j) (hQ : ∀ a∈Q,admissible m (v a))
    (hQD : Q⊆D) (hF : ∀ x∈grid m,F x⊆D)
    (ha : ∀ x∈grid m,∀ a∈D,a∉F x ↔ a∈Q ∧ x≤v a) :
    harmonicScore (Q.image v) m ≤ log ((grid m).image F).card := by
  have hh := labeled_grid_harmonic Q v m hm hQ
  rwa [absence_profiles_eq D Q v m F hQD hF ha] at hh

/-- Witness-based lower bound for the right-hand side of the grid absence
theorem. Every independent axis/threshold slot contributes once; it is
legitimate for the same output ground element to witness several slots. -/
theorem grid_absence_selected_heads (D Q : Finset A) (v : A → (V → ℕ)) (m : V → ℕ)
    (F : (V → ℕ) → Finset A) (hm : ∀ j,1≤m j) (hQ : ∀ a∈Q,admissible m (v a))
    (hQD : Q⊆D) (hF : ∀ x∈grid m,F x⊆D)
    (ha : ∀ x∈grid m,∀ a∈D,a∉F x ↔ a∈Q ∧ x≤v a)
    (S : Finset (Head V)) (hS : S⊆heads m) (w : Head V → A)
    (hw : ∀ a∈S,w a∈Q ∧ v (w a) a.1=a.2) (E : Head V → ℝ)
    (hE : ∀ a∈S,E a≤visibility m a.1 (v (w a))) :
    (∑ a ∈ S,harmonic a.2*E a) ≤ log ((grid m).image F).card := by
  have ht := grid_absence_family_bound D Q v m F hm hQ hQD hF ha
  apply le_trans _ ht
  rw [score_as_heads]
  calc
    _ ≤ ∑ a ∈ S,harmonic a.2*maximalVisibility (Q.image v) m a.1 a.2 := by
      apply sum_le_sum
      intro a ha
      have hh := hw a ha
      apply mul_le_mul_of_nonneg_left ((hE a ha).trans (witness_le_maximal
        (mem_image_of_mem _ hh.1) hh.2)) (harmonic_pos (by exact_mod_cast (mem_heads.mp (hS ha)).1)).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun a ha _ => head_nonneg _ _ _ ha)

end
end FranklV10AbsenceFamily
#print axioms FranklV10AbsenceFamily.grid_absence_selected_heads
