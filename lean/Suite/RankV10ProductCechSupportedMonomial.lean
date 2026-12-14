import Suite.RankV10ProductCechMonomialContraction
namespace PPTRank

/-- The actual product of affine coordinate intersections on which a
given Laurent monomial is allowed (each projective affine chart is nonempty). -/
def productCechMonomialAllowed {I J : Type*} (N : Finset I) (M : Finset J)
    (s : Finset I) (t : Finset J) : Prop :=
  N⊆s ∧ M⊆t ∧ s.Nonempty ∧ t.Nonempty

/-- A toggle outside one nonempty negative support gives an actual
finite product-grid primitive in the precise cochain degree,
preserving Laurent support on both projective factors. -/
theorem product_cech_monomial_supported_cycle_has_primitive
    {I J R : Type*} [LinearOrder I] [LinearOrder J] [CommRing R]
    (N : Finset I) (M : Finset J) (q : ℕ)
    (c : Finset I→Finset J→R)
    (support : ∀ s t,¬productCechMonomialAllowed N M s t→c s t=0)
    (degree : ∀ s t,s.card+t.card≠q+2→c s t=0)
    (closed : ∀ s t,productCechDifferential c s t=0)
    (kill : (N.Nonempty ∧ ∃ k,k∉N) ∨ (M.Nonempty ∧ ∃ k,k∉M)) :
    ∃ e : Finset I→Finset J→R,
      (∀ s t,¬productCechMonomialAllowed N M s t→e s t=0) ∧
      (∀ s t,s.card+t.card≠q+1→e s t=0) ∧
      ∀ s t,productCechDifferential e s t=c s t := by
  classical
  rcases kill with ⟨hN,k,hk⟩|⟨hM,k,hk⟩
  · refine ⟨productCechFirstToggle k c,?_,?_,?_⟩
    · intro s t hs
      unfold productCechFirstToggle cechIncidenceToggle
      split_ifs with he
      · rfl
      · have hBad : ¬productCechMonomialAllowed N M (insert k s) t := by
          rintro ⟨hIn,hMt,_,ht⟩
          apply hs
          have hNs : N⊆s := by
            intro i hi
            rcases Finset.mem_insert.mp (hIn hi) with h|h
            · exact False.elim (hk (h ▸ hi))
            · exact h
          obtain ⟨i,hi⟩ := hN
          exact ⟨hNs,hMt,⟨i,hNs hi⟩,ht⟩
        simpa only [support _ _ hBad,mul_zero]
    · intro s t hs
      unfold productCechFirstToggle cechIncidenceToggle
      split_ifs with he
      · rfl
      · have he' : (insert k s).card+t.card≠q+2 := by
          rw [Finset.card_insert_of_not_mem he]
          omega
        simpa only [degree _ _ he',mul_zero]
    · intro s t
      have H := product_cech_first_toggle_contracts_actual_total k c s t
      have Hz : productCechFirstToggle k (productCechDifferential c) s t=0 := by
        unfold productCechFirstToggle cechIncidenceToggle
        split_ifs <;> simp [closed]
      rwa [Hz,add_zero] at H
  · refine ⟨productCechSecondToggle k c,?_,?_,?_⟩
    · intro s t hs
      unfold productCechSecondToggle cechIncidenceToggle
      split_ifs with he
      · rw [mul_zero]
      · have hBad : ¬productCechMonomialAllowed N M s (insert k t) := by
          rintro ⟨hNs,hIn,hs',_⟩
          apply hs
          have hMt : M⊆t := by
            intro i hi
            rcases Finset.mem_insert.mp (hIn hi) with h|h
            · exact False.elim (hk (h ▸ hi))
            · exact h
          obtain ⟨i,hi⟩ := hM
          exact ⟨hNs,hMt,hs',⟨i,hMt hi⟩⟩
        rw [support _ _ hBad,mul_zero,mul_zero]
    · intro s t hs
      unfold productCechSecondToggle cechIncidenceToggle
      split_ifs with he
      · rw [mul_zero]
      · have he' : s.card+(insert k t).card≠q+2 := by
          rw [Finset.card_insert_of_not_mem he]
          omega
        rw [degree _ _ he',mul_zero,mul_zero]
    · intro s t
      have H := product_cech_second_toggle_contracts_actual_total k c s t
      have Hz : productCechSecondToggle k (productCechDifferential c) s t=0 := by
        unfold productCechSecondToggle cechIncidenceToggle
        split_ifs <;> simp [closed]
      rwa [Hz,add_zero] at H

#print axioms product_cech_monomial_supported_cycle_has_primitive
end PPTRank
