import Suite.PrattV40QuantitativeSieveScales
import Suite.PrattV40QuantitativeCompoundFrequency

namespace QuantitativePratt
open scoped BigOperators ComplexConjugate
noncomputable section

theorem circlePhase_add (x y : ℝ) : circlePhase (x+y) = circlePhase x * circlePhase y := by
  unfold circlePhase
  rw [mul_add,unitPhase_add]

theorem circlePhase_pow (t : ℝ) (n : ℕ) :
    circlePhase ((n:ℝ)*t) = circlePhase t^n := by
  unfold circlePhase
  rw [show 2*Real.pi*((n:ℝ)*t) = (n:ℝ)*(2*Real.pi*t) by ring,phase_power]

theorem circlePhase_zpow_shift (t : ℝ) (z : ℤ) : circlePhase (t-(z:ℝ)) = circlePhase t := by
  have h (n : ℕ) : circlePhase (n:ℝ) = 1 := by
    have he := circlePhase_pow 1 n
    simp only [mul_one] at he
    have h1 : circlePhase 1 = 1 := by simpa [circlePhase] using unitPhase_two_pi
    simpa [h1] using he
  have hn : circlePhase (-(z:ℝ)) = 1 := by
    cases z with
    | ofNat n =>
      have hneg : circlePhase (-(n:ℝ)) = conj (circlePhase (n:ℝ)) := by
        unfold circlePhase
        rw [mul_neg,unitPhase_neg_conj]
      change circlePhase (-(n:ℝ)) = 1
      rw [hneg,h n,map_one]
    | negSucc n =>
      have hneg : -(Int.negSucc n:ℝ) = ((n+1:ℕ):ℝ) := by
        push_cast
        ring
      simp only [hneg]
      exact h (n+1)
  rw [sub_eq_add_neg,circlePhase_add,hn,mul_one]

theorem two_time_circlePhase_factor (r s : ℝ) (C M D : ℕ) :
    circlePhase (r*C+s*((C:ℝ)+M*D)) =
      circlePhase (r+s)^C * circlePhase (s*M*D) := by
  rw [show r*C+s*((C:ℝ)+M*D) = (C:ℝ)*(r+s)+s*M*D by ring, circlePhase_add,circlePhase_pow]

/-- Actual compound frequencies of the finite source, including their true
twofold ambiguity, satisfy the replacement large sieve with constant 4M. -/
theorem compound_frequency_large_sieve (F : Finset CompoundFrequencyIndex)
    (L M : ℕ) (hL : 0 < L) (hM : 2*(L:ℝ)^6 ≤ M)
    (hF : ∀ i ∈ F, i.Good L) (u : ℕ → ℂ) :
    (∑ i ∈ F, ‖∑ C ∈ Finset.range M, u C * circlePhase i.angle^C‖^2) ≤
      4*(M:ℝ) * ∑ C ∈ Finset.range M, ‖u C‖^2 := by
  classical
  let r := CompoundFrequencyIndex.representative
  let E := F.image r
  let g := fun t : ℝ => ‖∑ C ∈ Finset.range M, u C * circlePhase t^C‖^2
  have hfreq (i : CompoundFrequencyIndex) : circlePhase i.angle = circlePhase (r i) := by
    exact (circlePhase_zpow_shift i.angle ⌊i.angle⌋).symm
  have hpart : (∑ i ∈ F, g (r i)) ≤ 2 * ∑ t ∈ E, g t := by
    calc
      _ = ∑ t ∈ E, ∑ i ∈ F.filter (fun i => r i = t), g (r i) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem r hi) _
      _ ≤ ∑ t ∈ E, 2*g t := by
        apply Finset.sum_le_sum
        intro t _
        have hh := CompoundFrequencyIndex.fiber_card_le_two L F hF t
        calc
          _ = ∑ _i ∈ F.filter (fun i => r i = t), g t := Finset.sum_congr rfl
            (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
          _ = (((F.filter (fun i => r i = t)).card : ℕ):ℝ) * g t := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hc : (E.card : ℝ) ≤ (L:ℝ)^4 := by
    exact_mod_cast (Finset.card_image_le (s := F) (f := r)).trans
      (CompoundFrequencyIndex.raw_card_le L F hF)
  have hmain := elementary_circle_large_sieve_at_scale E id M L (by exact_mod_cast hL)
    hc hM (by
      rintro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact i.representative_range)
    (by
      rintro t ht s hs hts z
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
      exact CompoundFrequencyIndex.representative_spacing L hL i j (hF i hi) (hF j hj) hts z) u
  calc
    _ = ∑ i ∈ F, g (r i) := Finset.sum_congr rfl (fun i _ => by simp only [g,hfreq i])
    _ ≤ _ := hpart.trans ((mul_le_mul_of_nonneg_left hmain (by norm_num)).trans_eq (by ring))

#print axioms two_time_circlePhase_factor
#print axioms compound_frequency_large_sieve
end
end QuantitativePratt
