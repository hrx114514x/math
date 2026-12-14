import Suite.PrattResumeCarmichaelPowerMass

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_middle_recipient_reciprocal (σ M : ℕ) (hM : 2≤M) (hL : 1≤Real.log (M:ℝ))
    (t : ℝ) (ht : 1≤t) (E : Finset ℕ) (hE : ∀ q∈E,4≤q)
    (G : ℕ→Prop) (hG : ∀ q,G q→q.Prime ∧ q≤M)
    (hRow : ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,Pratt.prattGoodPath G q w) →
      ∑ w∈W,Pratt.prattTiltedWord σ t q w≤2*Real.sqrt (Real.log (q:ℝ))) :
    (∑ p∈(Pratt.prattExceptionalTop M E G).filter (fun p=>2≤p ∧ p≤M),1/(p:ℝ))≤
      5*(Real.log (M:ℝ))^(σ+2)*(∑ q∈E,1/(q:ℝ)) := by
  let L := Real.log (M:ℝ)
  let V := (Pratt.prattExceptionalTop M E G).filter (fun p=>2≤p ∧ p≤M)
  have hW := Pratt.pratt_actual_exceptional_top_weight σ M E G t ht hM
    (fun p hp=>by have H := hE p hp; omega) hG hRow
  have hTilt : (∑ q∈E,Pratt.prattLogWeight σ q)≤ ∑ q∈E,1/(q:ℝ) :=
    Finset.sum_le_sum (fun p hp=>Pratt.pratt_large_prime_tilt_le_reciprocal σ p (hE p hp))
  have hL0 : 0≤L := by dsimp [L]; linarith
  have hK : 0≤1+2*L^(1/2:ℝ)*(1+L) := by positivity
  have hK' : 1+2*L^(1/2:ℝ)*(1+L)≤5*L^2 := by
    have H := Real.rpow_le_rpow_of_exponent_le (show 1≤L from hL) (by norm_num : (1/2:ℝ)≤1)
    rw [Real.rpow_one] at H
    have H₂ := mul_le_mul_of_nonneg_right H (show 0≤2*(1+L) by positivity)
    have H₃ : 1≤L^2 := one_le_pow₀ hL
    nlinarith [mul_nonneg (show 0≤L-1 by linarith) hL0]
  have hMass : (∑ p∈V,Pratt.prattLogWeight σ p)≤5*L^2*(∑ p∈E,1/(p:ℝ)) := by
    have H := hW.trans (mul_le_mul_of_nonneg_left hTilt hK)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _=>
      Pratt.pratt_log_tilted_mass_nonneg σ p)).trans (H.trans ?_)
    exact mul_le_mul_of_nonneg_right hK' (by positivity)
  change (∑ p∈V,1/(p:ℝ))≤_
  exact ((Pratt.pratt_reciprocal_le_tilted_mass σ M V (fun p hp=>(Finset.mem_filter.mp hp).2)).trans
    (mul_le_mul_of_nonneg_left hMass (by positivity))).trans_eq (by rw [pow_add]; ring)

#print axioms source_middle_recipient_reciprocal
end
end QuantitativePratt
