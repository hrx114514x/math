import Suite.PrattResumeLabelCenteredBaseMoment
import Suite.PrattResumeLabelRenewalFirst
import Mathlib.Analysis.PSeries

namespace Pratt
open scoped BigOperators Classical Interval
noncomputable section

def prattLabelCenteredSquareError : ℝ :=
  64*(2/Real.log 2+8)^2 * (∑' q : ℕ, 1/(q:ℝ)^(3/2:ℝ))

theorem pratt_label_centered_square_error
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) (c : ℝ) (hc : |c|≤8)
    (S : Finset ℕ) (hS : ∀ q∈S,q.Prime) :
    ((∑ q∈S,(prattLabelCentered g c q)^2/((q:ℝ)-1)^2)≤prattLabelCenteredSquareError) ∧
    ((∑ q∈S,(prattLabelCentered g c q)^2/((q:ℝ)*((q:ℝ)-1)))≤prattLabelCenteredSquareError) := by
  let B := 2/Real.log 2+8
  let Y := prattLabelCentered g c
  let w (q : ℕ) := 1/(q:ℝ)^(3/2:ℝ)
  have hB : 0≤B := by unfold B; positivity
  have hW : Summable w := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hSum (f : ℕ→ℝ) (hf : ∀ q∈S,f q≤ (Y q)^2/((q:ℝ)/2)^2) :
      (∑ q∈S,f q)≤prattLabelCenteredSquareError := by
    have hTerm (q : ℕ) (hq : q∈S) : (Y q)^2/((q:ℝ)/2)^2≤(64*B^2)*w q := by
      have hq₀ : 0<(q:ℝ) := by exact_mod_cast (hS q hq).pos
      have hY := pratt_label_centered_actual_pointwise g c hg hc q (hS q hq)
      have hL : Real.log (q:ℝ)≤4*(q:ℝ)^(1/4:ℝ) := by
        have H := Real.log_natCast_le_rpow_div q (by norm_num : 0<(1/4:ℝ))
        linarith
      have H : |Y q|≤(4*B)*(q:ℝ)^(1/4:ℝ) :=
        hY.trans ((mul_le_mul_of_nonneg_left hL hB).trans_eq (by ring))
      have H₂ := (sq_le_sq₀ (abs_nonneg (Y q)) (by positivity : 0≤(4*B)*(q:ℝ)^(1/4:ℝ))).mpr H
      rw [sq_abs, mul_pow] at H₂
      have hPow : ((q:ℝ)^(1/4:ℝ))^2 = (q:ℝ)^(1/2:ℝ) := by
        rw [← Real.rpow_natCast ((q:ℝ)^(1/4:ℝ)) 2, ← Real.rpow_mul hq₀.le]
        norm_num
      rw [hPow] at H₂
      calc
        _ ≤ ((4*B)^2*(q:ℝ)^(1/2:ℝ))/((q:ℝ)/2)^2 :=
          div_le_div_of_nonneg_right H₂ (sq_nonneg _)
        _ = 64*B^2*((q:ℝ)^(1/2:ℝ)/(q:ℝ)^2) := by ring
        _ = _ := by
          unfold w
          rw [←Real.rpow_natCast (q:ℝ) 2,←Real.rpow_sub hq₀]
          norm_num only [Nat.cast_ofNat]
          rw [Real.rpow_neg hq₀.le,one_div]
    refine (Finset.sum_le_sum (fun q hq=>(hf q hq).trans (hTerm q hq))).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hW.sum_le_tsum S (fun q _=>by unfold w; positivity)) (by positivity)
  constructor
  · apply hSum
    intro q hq
    have h₂ : (2:ℝ)≤q := by exact_mod_cast (hS q hq).two_le
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      ((sq_le_sq₀ (by positivity : 0≤(q:ℝ)/2) (by linarith : 0≤(q:ℝ)-1)).mpr (by linarith))
  · apply hSum
    intro q hq
    have h₂ : (2:ℝ)≤q := by exact_mod_cast (hS q hq).two_le
    have HH := mul_le_mul_of_nonneg_left (show (q:ℝ)/2 ≤ (q:ℝ)-1 by linarith)
      (show 0≤(q:ℝ) by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

theorem pratt_label_centered_interior_diagonal_model
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) (c u : ℝ) (hc : |c|≤8) (hu : 0≤u) :
    prattLabelPrimeChildModel ⌊Real.exp u⌋₊ (fun q=>(prattLabelCentered g c q)^2)
      ≤ prattLabelCenteredActualMoment g c u+
          (∫ t in (0:ℝ)..u,prattLabelCenteredActualMoment g c t)+prattLabelCenteredSquareError := by
  rw [pratt_label_renewal_partial_source _ _ hu]
  apply add_le_add_left
  exact (pratt_label_centered_square_error g hg c hc _ (fun q hq=>(Finset.mem_filter.mp hq).2)).2

#print axioms pratt_label_centered_square_error
#print axioms pratt_label_centered_interior_diagonal_model
end
end Pratt
