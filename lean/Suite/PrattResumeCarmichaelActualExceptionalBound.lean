import Suite.PrattResumeCarmichaelSelectedPower

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1550000

def cutoffPowerBadInitial (Y X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (cutoffPowerBad Y)

def cutoffPowerBadParentPrimes (Y X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc Y X).filter (fun r=>r.Prime ∧ cutoffPowerBad Y (r-1))

/-- The literal bad initial integers, with exact reciprocal bounds and no
sieve assumption. -/
theorem cutoffPowerBadInitial_card (Y X : ℕ) (hY : 2≤Y) :
    ((cutoffPowerBadInitial Y X).card:ℝ)≤(X:ℝ)*(1/((Y:ℝ)-1)+1/(Y:ℝ)) := by
  classical
  let I := Finset.Icc 2 X
  let D (q : ℕ) := (Finset.Icc 1 X).filter (fun n => cutoffPowerSelected Y q∣n)
  have hS : cutoffPowerBadInitial Y X⊆I.biUnion D := by
    intro n hn
    obtain ⟨hN,hbad⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn,hX⟩ := Finset.mem_Icc.mp hN
    obtain ⟨q,hq,hd⟩ := cutoffPowerBad_selected_dvd Y X n hn hX hbad
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hN,hd⟩⟩
  calc
    _ ≤ ∑ q∈I,((D q).card:ℝ) := by
      exact_mod_cast ((Finset.card_le_card hS).trans Finset.card_biUnion_le)
    _ ≤ ∑ q∈I,(X:ℝ)*(1/(cutoffPowerSelected Y q:ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have H := pratt_card_positive_multiples_le X _ (cutoffPowerSelected_pos Y q (Finset.mem_Icc.mp hq).1)
      exact H.trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (cutoffPowerSelected_reciprocal_sum Y X hY) (by positivity)

/-- Actual bad prime parents contribute O((1+log X)/Y) reciprocal mass.
Primality was not needed by the arithmetic bound, only for the named set. -/
theorem cutoffPowerBadParentPrimes_mass (Y X : ℕ) (hY : 2≤Y) (hX : 0<X) :
    (∑ r∈cutoffPowerBadParentPrimes Y X,1/(r:ℝ))≤
      (1+Real.log (X:ℝ))*(1/((Y:ℝ)-1)+1/(Y:ℝ)) := by
  classical
  let I := Finset.Icc 2 X
  let D (q : ℕ) := (Finset.Icc 2 X).filter (fun r => cutoffPowerSelected Y q∣r-1)
  let w (r : ℕ) := 1/(r:ℝ)
  have hw (r : ℕ) : 0≤w r := by dsimp [w]; positivity
  have hS : cutoffPowerBadParentPrimes Y X⊆I.biUnion D := by
    intro r hr
    obtain ⟨hR,_,hBad⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrY,hrX⟩ := Finset.mem_Icc.mp hR
    have h2 := hY.trans hrY
    obtain ⟨q,hq,hd⟩ := cutoffPowerBad_selected_dvd Y X (r-1) (by omega) (by omega) hBad
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2,hrX⟩,hd⟩⟩
  calc
    _ ≤ ∑ r∈I.biUnion D,w r := Finset.sum_le_sum_of_subset_of_nonneg hS (fun q _ _=>hw q)
    _ ≤ ∑ q∈I,∑ r∈D q,w r := pratt_biUnion_nonneg_sum I D w hw
    _ ≤ ∑ q∈I,(1+Real.log (X:ℝ))*(1/(cutoffPowerSelected Y q:ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have H := pratt_shifted_harmonic_multiples X _ hX (cutoffPowerSelected_pos Y q (Finset.mem_Icc.mp hq).1)
      exact H.trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hL : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
      exact mul_le_mul_of_nonneg_left (cutoffPowerSelected_reciprocal_sum Y X hY) (by linarith)

#print axioms cutoffPowerBadInitial_card
#print axioms cutoffPowerBadParentPrimes_mass
end
end Pratt
