import Suite.PrattResumeLabelDepthPhaseLinearErrorL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1350000

def prattLabelPrimeRMS (F : ℕ→ℂ) (u : ℝ) : ℝ :=
  Real.sqrt (prattLabelPrimeMeanSqNorm F u)

theorem pratt_label_prime_rms_triangle (F G : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeRMS (fun p=>F p+G p) u≤prattLabelPrimeRMS F u+prattLabelPrimeRMS G u := by
  let P := prattLabelExpPrimeCut u
  let A := ∑ p∈P,‖F p‖^2
  let B := ∑ p∈P,‖G p‖^2
  let C := ∑ p∈P,‖F p‖*‖G p‖
  let D := ∑ p∈P,‖F p+G p‖^2
  have ha : 0≤A := by unfold A; positivity
  have hb : 0≤B := by unfold B; positivity
  have hc : 0≤C := by unfold C; positivity
  have hd : 0≤D := by unfold D; positivity
  have hCS : C^2≤A*B := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hC : C≤Real.sqrt A*Real.sqrt B := by
    rw [←Real.sqrt_mul ha]
    exact (Real.le_sqrt hc (mul_nonneg ha hb)).mpr hCS
  have hD : D≤A+B+2*C := by
    refine (Finset.sum_le_sum (s:=P) (fun p _=>pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (F p) (G p)) 2)).trans_eq ?_
    simp_rw [show ∀ p,(‖F p‖+‖G p‖)^2=‖F p‖^2+‖G p‖^2+2*(‖F p‖*‖G p‖) by intros; ring,
      Finset.sum_add_distrib,←Finset.mul_sum]
    rfl
  have h := (Real.sqrt_le_iff).mpr ⟨show 0≤Real.sqrt A+Real.sqrt B by positivity,show
      D≤(Real.sqrt A+Real.sqrt B)^2 by
    have ha' := Real.sq_sqrt ha
    have hb' := Real.sq_sqrt hb
    nlinarith only [hD,hC,ha',hb']⟩
  change Real.sqrt (D/(P.card:ℝ))≤Real.sqrt (A/(P.card:ℝ))+Real.sqrt (B/(P.card:ℝ))
  rw [Real.sqrt_div hd,Real.sqrt_div ha,Real.sqrt_div hb,←add_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

theorem pratt_label_prime_rms_neg (F : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeRMS (fun p=>-F p) u=prattLabelPrimeRMS F u := by
  simp only [prattLabelPrimeRMS,prattLabelPrimeMeanSqNorm,prattLabelDepthMeanSquare,norm_neg]

theorem pratt_label_prime_rms_reverse_triangle (F G : ℕ→ℂ) (u : ℝ) :
    |prattLabelPrimeRMS F u-prattLabelPrimeRMS G u|≤prattLabelPrimeRMS (fun p=>F p-G p) u := by
  have hF := pratt_label_prime_rms_triangle (fun p=>F p-G p) G u
  have hG := pratt_label_prime_rms_triangle (fun p=>-(F p-G p)) F u
  simp only [sub_add_cancel] at hF
  have he (p : ℕ) : -(F p-G p)+F p=G p := by ring
  simp only [he,pratt_label_prime_rms_neg] at hG
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms pratt_label_prime_rms_reverse_triangle
end
end Pratt
