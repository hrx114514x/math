import Suite.PrattResumeTinyRenewal

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

variable {α : Type*} [Fintype α]

/-- Actual numerical combination of the manuscript's three sieve
    estimates. The exact medium/high rate contributes 1/64, attachment
    1/32, and the retained tiny continuation its proven frontier tail. -/
theorem pratt_large_tiny_block_half
    (L R : α→α→ℝ) (A B U : α→ℝ) (τ : ℝ)
    (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hL : ∀ q r,0≤L q r)
    (hLR : ∀ q r,L q r≤R q r)
    (hU : ∀ q,16≤U q) (hOrder : ∀ q r, 0<L q r → U q≤U r)
    (hA : ∀ q,1≤A q) (hB : ∀ q,B q≤A q+2/Real.sqrt (U q))
    (hLarge : ∀ q,(∑ r,L q r)≤1/64)
    (hAttach : ∀ q,(∑ r,R q r*(A r-1))≤1/32) :
    ∀ q, (∑ r,τ*L q r*B r)≤1/2 := by
  intro q
  have HS (r : α) : 4≤Real.sqrt (U r) :=
    (Real.le_sqrt (by norm_num) (by linarith [hU r])).mpr (by norm_num; exact hU r)
  have HU (r : α) : 0<Real.sqrt (U r) := (by norm_num : (0:ℝ)<4).trans_le (HS r)
  have HT (r : α) : 2/Real.sqrt (U r)≤(1/2:ℝ) :=
    (div_le_iff₀ (HU r)).mpr (by linarith [HS r])
  have hRow :
      (∑ r,L q r*B r)≤(3/2:ℝ)*(∑ r,L q r)+(∑ r,R q r*(A r-1)) := by
    have Hbound (r : α) : L q r*B r≤(3/2:ℝ)*L q r+R q r*(A r-1) := by
      have H := mul_le_mul_of_nonneg_left (hB r) (hL q r)
      have H' := mul_le_mul_of_nonneg_left (HT r) (hL q r)
      have H'' := mul_le_mul_of_nonneg_right (hLR q r) (sub_nonneg.mpr (hA r))
      nlinarith only [H,H',H'']
    exact (Finset.sum_le_sum (fun r _=>Hbound r)).trans_eq (by rw [Finset.sum_add_distrib,Finset.mul_sum])
  have hNum : (∑ r,L q r*B r)≤(3/2:ℝ)*(1/64)+(1/32) :=
    hRow.trans (add_le_add (mul_le_mul_of_nonneg_left (hLarge q) (by norm_num)) (hAttach q))
  have H₁ := mul_le_mul_of_nonneg_left hNum hτ
  have H₂ := mul_le_mul_of_nonneg_right hτ₂ (show 0≤(3/2:ℝ)*(1/64)+(1/32) by norm_num)
  calc
    _ = τ*(∑ r,L q r*B r) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ ≤ _ := H₁.trans (H₂.trans (by norm_num))

#print axioms pratt_large_tiny_block_half
end
end Pratt
