import Suite.PrattV40QuantitativeCircleGram
import Suite.PrattV40QuantitativeGramLargeSieve

namespace QuantitativePratt
open scoped BigOperators ComplexConjugate
noncomputable section

def circleGramEntry (a b : ℝ) (M : ℕ) : ℝ :=
  ‖∑ j ∈ Finset.range M, conj (circlePhase a^j) * circlePhase b^j‖

/-- The elementary near/far split gives a usable absolute Gram row bound.
There is no logarithmic sieve or orthogonality assumption here. -/
theorem circle_gram_row_bound {I : Type*} (F : Finset I) (a : I → ℝ)
    (M : ℕ) (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (ha : ∀ i ∈ F, 0 ≤ a i ∧ a i < 1)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ z : ℤ, δ ≤ |a i-a j-z|)
    (i : I) (hi : i ∈ F) :
    (∑ j ∈ F, circleGramEntry (a i) (a j) M) ≤
      (M : ℝ) + (2*r/δ+1)/(2*δ) + (F.card : ℝ)/(2*r) := by
  classical
  let T := F.erase i
  let U := T.filter (fun j => |circleSignedOffset (a i) (a j)| ≤ r)
  let V := T.filter (fun j => ¬ |circleSignedOffset (a i) (a j)| ≤ r)
  let G := fun j => circleGramEntry (a i) (a j) M
  have hg (j : I) (hj : j ∈ T) :
      G j ≤ 1/(2*|circleSignedOffset (a i) (a j)|) ∧ δ ≤ |circleSignedOffset (a i) (a j)| := by
    have hj' := (Finset.mem_erase.mp hj)
    have ht := hsep j hj'.2 i hi hj'.1 (circleOffsetShift (a i) (a j))
    rw [← circleSignedOffset_eq_sub] at ht
    exact ⟨circle_phase_gram_offdiag (a i) (a j) M (ha i hi) (ha j hj'.2) (hδ.trans_le ht),ht⟩
  have hU' : (U.card : ℝ) ≤ 2*r/δ+1 := circle_near_card T a (a i) δ r hδ hr.le
    (fun j hj k hk h => hsep j (Finset.mem_erase.mp hj).2 k (Finset.mem_erase.mp hk).2 h)
  have hU : (∑ j ∈ U, G j) ≤ (2*r/δ+1)/(2*δ) := by
    calc
      _ ≤ ∑ _j ∈ U, 1/(2*δ) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hb,hsep'⟩ := hg j ((Finset.mem_filter.mp hj).1)
        exact hb.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hsep' (by norm_num)))
      _ = (U.card:ℝ)/(2*δ) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right hU' (by positivity)
  have hV : (∑ j ∈ V, G j) ≤ (F.card : ℝ)/(2*r) := by
    have hsub : V ⊆ F := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    calc
      _ ≤ ∑ _j ∈ V, 1/(2*r) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hb,_⟩ := hg j (Finset.mem_filter.mp hj).1
        have hd : r ≤ |circleSignedOffset (a i) (a j)| :=
          le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)
        exact hb.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hd (by norm_num)))
      _ = (V.card : ℝ)/(2*r) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  have hT : (∑ j ∈ T, G j) + G i = ∑ j ∈ F, G j := Finset.sum_erase_add _ _ hi
  have hsplit : (∑ j ∈ U, G j) + (∑ j ∈ V, G j) = ∑ j ∈ T, G j :=
    Finset.sum_filter_add_sum_filter_not T (fun j => |circleSignedOffset (a i) (a j)| ≤ r) G
  have hdiag : G i = M := circle_phase_gram_diag (a i) M
  change (∑ j ∈ F, G j) ≤ _
  linarith

/-- A self-contained elementary additive large sieve sufficient for
the source's prefix lengths. For separation δ and a chosen radius r,
the squared Fourier energy is bounded by the derived Gram row constant. -/
theorem elementary_circle_large_sieve {I : Type*} (F : Finset I) (a : I → ℝ)
    (M : ℕ) (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (ha : ∀ i ∈ F, 0 ≤ a i ∧ a i < 1)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ z : ℤ, δ ≤ |a i-a j-z|)
    (f : ℕ → ℂ) :
    (∑ i ∈ F, ‖∑ j ∈ Finset.range M, f j * circlePhase (a i)^j‖^2) ≤
      ((M : ℝ) + (2*r/δ+1)/(2*δ) + (F.card : ℝ)/(2*r)) *
        ∑ j ∈ Finset.range M, ‖f j‖^2 := by
  apply gram_row_fourier_bound F (Finset.range M) (fun j i => circlePhase (a i)^j) f
  · positivity
  · exact circle_gram_row_bound F a M δ r hδ hr ha hsep
  · intro l hl
    simp_rw [← circle_phase_gram_symm (a l) _ M]
    exact circle_gram_row_bound F a M δ r hδ hr ha hsep l hl

#print axioms circle_gram_row_bound
#print axioms elementary_circle_large_sieve
end
end QuantitativePratt
