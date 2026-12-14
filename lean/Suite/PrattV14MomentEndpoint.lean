import Suite.PrattV14FourierIntervalError
import Mathlib.Data.Fintype.BigOperators

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

/-- The endpoint errors from every frequency and denominator tuple may be
    summed before taking constants. The Fourier coefficients are summed in
    each slot and no independence of the error itself is assumed. -/
theorem frequency_endpoint_total_bound {ι R A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype R] [Fintype A] (coeff : ι→R→A→ℂ)
    (err : (ι→R)→(ι→A)→ℂ) (D X : ℝ) (hD : 0≤D) (hX : 0≤X)
    (hErr : ∀ r a, ‖err r a‖≤D) (hCoeff : ∀ i r, (∑ a, ‖coeff i r a‖)≤X) :
    ‖∑ r : ι→R, ∑ a : ι→A, err r a*(∏ i,coeff i (r i) (a i))‖ ≤
      (Fintype.card R:ℝ)^(Fintype.card ι)*D*X^(Fintype.card ι) := by
  classical
  have H (r : ι→R) :
      ‖∑ a : ι→A, err r a*(∏ i,coeff i (r i) (a i))‖ ≤ D*X^(Fintype.card ι) := by
    calc
      _ ≤ ∑ a : ι→A, ‖err r a*(∏ i,coeff i (r i) (a i))‖ := norm_sum_le _ _
      _ ≤ ∑ a : ι→A,D*(∏ i,‖coeff i (r i) (a i)‖) := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_right (hErr r a) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      _ = D*∏ i,∑ a,‖coeff i (r i) a‖ := by
        rw [← Finset.mul_sum,Fintype.prod_sum]
      _ ≤ D*X^(Fintype.card ι) := by
        apply mul_le_mul_of_nonneg_left _ hD
        have hprod := Finset.prod_le_prod (s:=(Finset.univ : Finset ι)) (fun i _ =>
          Finset.sum_nonneg (fun _ _ => norm_nonneg (coeff i (r i) _))) (fun i _ => hCoeff i (r i))
        simpa only [Finset.prod_const,Finset.card_univ] using hprod
  calc
    _ ≤ ∑ r : ι→R, ‖∑ a : ι→A, err r a*(∏ i,coeff i (r i) (a i))‖ := norm_sum_le _ _
    _ ≤ ∑ _r : ι→R,(D*X^(Fintype.card ι)) := Finset.sum_le_sum (fun r _ => H r)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]; ring

/-- Source scaling: a common denominator cutoff Z costs at most
    Z^(2t), where t is the number of moment slots (=2k in the manuscript).
    With Z^(2t) ≤ √Q this directly gives the claimed period-error term. -/
theorem frequency_endpoint_Z_scaling {ι R A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype R] [Fintype A] (coeff : ι→R→A→ℂ)
    (err : (ι→R)→(ι→A)→ℂ) (Z X Q : ℝ) (hZ : 0≤Z) (hX : 0≤X)
    (hR : (Fintype.card R:ℝ)≤Z) (hErr : ∀ r a, ‖err r a‖≤Z^(Fintype.card ι))
    (hCoeff : ∀ i r, (∑ a, ‖coeff i r a‖)≤X)
    (hQ : Z^(2*Fintype.card ι)≤Q) :
    ‖∑ r : ι→R, ∑ a : ι→A, err r a*(∏ i,coeff i (r i) (a i))‖ ≤ Q*X^(Fintype.card ι) := by
  apply (frequency_endpoint_total_bound coeff err _ _ (pow_nonneg hZ _) hX hErr hCoeff).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hX _)
  calc
    _ ≤ Z^(Fintype.card ι)*Z^(Fintype.card ι) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR _) (pow_nonneg hZ _)
    _ ≤ Q := by rw [← pow_add,← two_mul]; exact hQ

#print axioms frequency_endpoint_total_bound
#print axioms frequency_endpoint_Z_scaling
end
end Pratt
