import Suite.PrattResumeDyadicExceptionMass
import Suite.PrattResumePressureExplicitInputs




namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5500000

/-- The actual union of literal P exception sets across candidate
dyads has reciprocal mass O(V^(1−D)). The pointwise exceptional
hypothesis is only the manuscript's per-dyad cardinal bound. -/
theorem pratt_seed_P_exception_reciprocal
    (I : Finset ℕ) (E : ℕ→Finset ℕ) (C D u V b : ℝ)
    (hC : 0≤C) (hD : 0≤D) (hV : 0<V) (hb : 0<b)
    (hI : (I.card:ℝ)≤V) (hu : b*V≤u)
    (hLo : ∀ i∈I, u≤Real.log ((2^i:ℕ):ℝ))
    (hE : ∀ i∈I, ∀ q∈E i, 2^i<q)
    (hCnt : ∀ i∈I,((E i).card:ℝ)≤C*((2^i:ℕ):ℝ)/(Real.log ((2^i:ℕ):ℝ))^D) :
    ∑ q∈I.biUnion E,1/(q:ℝ)≤(C/b^D)*V^(1-D) := by
  have hu0 : 0<u := (mul_pos hb hV).trans_le hu
  have hOne (i : ℕ) (hi : i∈I) : ∑ q∈E i,1/(q:ℝ)≤C/u^D := by
    have h2 : (0:ℝ)<((2^i:ℕ):ℝ) := by positivity
    have hlog : 0<Real.log ((2^i:ℕ):ℝ) := hu0.trans_le (hLo i hi)
    calc
      _ ≤ ∑ _q∈E i,1/((2^i:ℕ):ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        exact one_div_le_one_div_of_le h2 (by exact_mod_cast (hE i hi q hq).le)
      _ = ((E i).card:ℝ)*(1/((2^i:ℕ):ℝ)) := by simp
      _ ≤ (C*((2^i:ℕ):ℝ)/(Real.log ((2^i:ℕ):ℝ))^D)*(1/((2^i:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right (hCnt i hi) (by positivity)
      _ = C/(Real.log ((2^i:ℕ):ℝ))^D := by
        rw [div_mul_eq_mul_div, mul_assoc, mul_one_div_cancel h2.ne', mul_one]
      _ ≤ _ := div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hu0 D)
        (Real.rpow_le_rpow hu0.le (hLo i hi) hD)
  calc
    _ ≤ ∑ i∈I,∑ q∈E i,1/(q:ℝ) := pratt_biUnion_nonneg_sum I E _ (fun q=>by positivity)
    _ ≤ ∑ _i∈I,C/u^D := Finset.sum_le_sum hOne
    _ = (I.card:ℝ)*(C/u^D) := by simp
    _ ≤ V*(C/u^D) := mul_le_mul_of_nonneg_right hI (by positivity)
    _ ≤ V*(C/(b*V)^D) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hC (by positivity) (Real.rpow_le_rpow (by positivity) hu hD)) hV.le
    _ = _ := by
      rw [Real.mul_rpow hb.le hV.le,Real.rpow_sub hV,Real.rpow_one]
      ring

#print axioms pratt_seed_P_exception_reciprocal
end
end Pratt
