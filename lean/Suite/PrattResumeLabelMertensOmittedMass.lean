import Suite.PrattResumeLabelMertensBand
import Mathlib.Analysis.SpecificLimits.Normed

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- The reciprocal mass of any union of genuinely omitted source bands,
with one uniform geometric error (not an assumed independence factor). -/
theorem pratt_label_mertens_omitted_mass (C κ U : ℝ) (S T : Finset ℕ)
    (hC : 2≤C) (hU : 0<U) (hUκ : 1≤U^κ) :
    ((S\T).card:ℝ)*Real.log C-4*prattLabelMertensError/U^κ≤
      ∑ p∈(S\T).biUnion (prattLabelBand C κ U),1/(p:ℝ) := by
  classical
  let I := S\T
  let r := (8*C)⁻¹
  have hr : 0≤r := by unfold r; positivity
  have hr₂ : r≤1/2 := by
    unfold r
    rw [←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hr₁ : r<1 := by linarith
  have hUp : 0<U^κ := by linarith
  have hM := pratt_label_mertens_error_nonneg
  have Hden (i : ℕ) :
      2*prattLabelMertensError/prattLabelBandStart C κ U i =
        (2*prattLabelMertensError/U^κ)*r^i := by
    unfold r prattLabelBandStart
    rw [inv_pow]
    ring
  have hError :
      (∑ i∈I,2*prattLabelMertensError/prattLabelBandStart C κ U i)≤
        4*prattLabelMertensError/U^κ := by
    rw [Finset.sum_congr rfl (fun i _=>Hden i),←Finset.mul_sum]
    have Hsum := hasSum_geometric_of_lt_one hr hr₁
    have hh := Hsum.summable.sum_le_tsum I (fun j _=>pow_nonneg hr j)
    rw [Hsum.tsum_eq] at hh
    have h : (1-r)⁻¹≤2 := (inv_le_comm₀ (by linarith : 0<1-r) (by norm_num : (0:ℝ)<2)).mpr (by
      norm_num; linarith)
    exact (mul_le_mul_of_nonneg_left (hh.trans h) (by positivity)).trans_eq (by ring)
  have hMass (i : ℕ) (hi : i∈I) :
      Real.log C-2*prattLabelMertensError/prattLabelBandStart C κ U i≤
        ∑ p∈prattLabelBand C κ U i,1/(p:ℝ) := by
    have Hstart : 1≤prattLabelBandStart C κ U i := by
      unfold prattLabelBandStart
      exact hUκ.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_pow₀ (by linarith : 1≤8*C) : 1≤(8*C)^i) hUp.le)
    have H := (abs_le.mp (pratt_label_mertens_actual_band C κ U i (by linarith) Hstart)).1
    linarith only [H]
  change (I.card:ℝ)*Real.log C-4*prattLabelMertensError/U^κ≤_
  rw [Finset.sum_biUnion (fun i _ j _ hij=>pratt_label_band_separated C κ U hC hU i j hij)]
  have HH := Finset.sum_le_sum hMass
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at HH
  linarith only [HH,hError]

#print axioms pratt_label_mertens_omitted_mass
end
end Pratt
