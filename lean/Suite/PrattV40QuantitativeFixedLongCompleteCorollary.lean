import Suite.PrattV40QuantitativeFixedLongUniformAllX
import Suite.PrattV40QuantitativeFixedLongPowerPrimeHeight
import Suite.PrattV40QuantitativeFixedLongPowerCarmichael
import Suite.PrattV40QuantitativeSourceFixedStartLogstarCard

namespace QuantitativePratt
open Classical Filter
noncomputable section

/-- The original Section 10 corollary, with one common power exponent
for every prime start, exceptional prime heights, and Carmichael words. -/
theorem source_complete_power_saving_corollary (a : ℝ) (ha : 0<a) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧
      (∀ X : ℝ,2≤X→∀ q : ℕ,q.Prime→∀ Z : Finset (List ℕ),
        (∀ w∈Z,(∀ m∈w,0<m) ∧ (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
          (Pratt.readPrimePath q w:ℝ)≤q*X ∧ a*Real.log X≤w.length) →
        (Z.card:ℝ)≤C*X^(1-δ)) ∧
      ∀ᶠ M : ℕ in atTop,
        ((sourcePrimeHeightExceptional M a).card:ℝ)+((sourceCarmichaelPowerExceptional M a).card:ℝ) ≤
          C*(M:ℝ)^(1-δ) := by
  obtain ⟨δ₁,C₁,hδ₁,hC₁,H⟩:=source_shift_uniform_long_power_all a ha
  obtain ⟨δ₂,C₂,hδ₂,hC₂,Hp⟩:=source_prime_height_power_saving a ha
  obtain ⟨δ₃,C₃,hδ₃,hC₃,Hc⟩:=source_carmichael_power_saving a ha
  let δ := min (1/2:ℝ) (min δ₁ (min δ₂ δ₃))
  have hδ : 0<δ := lt_min (by norm_num) (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  have h1 : δ≤δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ≤δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ≤δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,C₁+C₂+C₃,hδ,by linarith,?_,?_⟩
  · intro X hX q hq Z hZ
    exact (H X hX q hq Z hZ).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [h1])) hC₁.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · filter_upwards [Hp,Hc,eventually_ge_atTop (1:ℕ)] with M hp hc hM
    have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
    have hE2 : 1-δ₂≤1-δ := by linarith only [h2]
    have hE3 : 1-δ₃≤1-δ := by linarith only [h3]
    have H₂ := hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 hE2) hC₂.le)
    have H₃ := hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 hE3) hC₃.le)
    calc
      _ ≤ C₂*(M:ℝ)^(1-δ)+C₃*(M:ℝ)^(1-δ) := add_le_add H₂ H₃
      _ = (C₂+C₃)*(M:ℝ)^(1-δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def sourceFixedStartLongWords (a X : ℝ) (q : ℕ) : Finset (List ℕ) :=
  (sourceFixedStartWords X q).filter (fun w=>a*Real.log X≤w.length)

theorem source_complete_power_saving_chain_card (a : ℝ) (ha : 0<a) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧
      (∀ X : ℝ,2≤X→∀ q : ℕ,q.Prime→
        ((sourceFixedStartLongWords a X q).card:ℝ)≤C*X^(1-δ)) ∧
      ∀ᶠ M : ℕ in atTop,
        ((sourcePrimeHeightExceptional M a).card:ℝ)+((sourceCarmichaelPowerExceptional M a).card:ℝ)≤
          C*(M:ℝ)^(1-δ) := by
  obtain ⟨δ,C,hδ,hC,H,HM⟩ := source_complete_power_saving_corollary a ha
  refine ⟨δ,C,hδ,hC,?_,HM⟩
  intro X hX q hq
  apply H X hX q hq (sourceFixedStartLongWords a X q)
  intro w hw
  obtain ⟨hw,hLong⟩ := Finset.mem_filter.mp hw
  obtain ⟨hm,hp,hX'⟩ := (source_fixed_start_words_membership X q hq w).mp hw
  exact ⟨hm,hp,hX',hLong⟩

/-- Real ambient x version of both original exceptional cardinalities.
Since each threshold depends only on its counted label, the true
count below a real X is exactly the count up to floor X. -/
theorem source_complete_power_saving_corollary_real (a : ℝ) (ha : 0<a) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧
      (∀ X : ℝ,2≤X→∀ q : ℕ,q.Prime→
        ((sourceFixedStartLongWords a X q).card:ℝ)≤C*X^(1-δ)) ∧
      ∀ᶠ X : ℝ in atTop,
        ((sourcePrimeHeightExceptional ⌊X⌋₊ a).card:ℝ)+((sourceCarmichaelPowerExceptional ⌊X⌋₊ a).card:ℝ)≤
          C*X^(1-δ) := by
  obtain ⟨δ₀,C,hδ₀,hC,H,HX⟩ := source_complete_power_saving_chain_card a ha
  let δ := min δ₀ (1/2)
  have hδ : 0<δ := lt_min hδ₀ (by norm_num)
  have hδD : δ≤δ₀ := min_le_left _ _
  have hδ1 : δ≤1/2 := min_le_right _ _
  have hExponent : 0≤1-δ := by linarith
  refine ⟨δ,C,hδ,hC,?_,?_⟩
  · intro X hX q hq
    exact (H X hX q hq).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC.le)
  have hFloor : Tendsto (fun X : ℝ=>⌊X⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [hFloor.eventually HX,hFloor.eventually (eventually_ge_atTop (1:ℕ)),
    eventually_ge_atTop (1:ℝ)] with X hX hF h1
  have hF1 : (1:ℝ)≤⌊X⌋₊ := by exact_mod_cast hF
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact (Real.rpow_le_rpow_of_exponent_le hF1 (by linarith)).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans h1)) hExponent)

#print axioms source_complete_power_saving_corollary
#print axioms source_complete_power_saving_chain_card
#print axioms source_complete_power_saving_corollary_real
end
end QuantitativePratt
