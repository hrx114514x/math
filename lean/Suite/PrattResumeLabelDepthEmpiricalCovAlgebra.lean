import Suite.PrattResumeLabelDepthCovariancePhase
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1050000

theorem pratt_label_empirical_mean_sub (F G : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeEmpiricalMean (fun p=>F p-G p) u=
    prattLabelPrimeEmpiricalMean F u-prattLabelPrimeEmpiricalMean G u := by
  unfold prattLabelPrimeEmpiricalMean
  rw [Finset.sum_sub_distrib,sub_div]

theorem pratt_label_empirical_mean_mul (a : ℂ) (F : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeEmpiricalMean (fun p=>a*F p) u=a*prattLabelPrimeEmpiricalMean F u := by
  unfold prattLabelPrimeEmpiricalMean
  rw [←Finset.mul_sum,mul_div_assoc]

theorem pratt_label_empirical_cov_sub_left (F G J : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeEmpiricalCov (fun p=>F p-G p) J u=
    prattLabelPrimeEmpiricalCov F J u-prattLabelPrimeEmpiricalCov G J u := by
  unfold prattLabelPrimeEmpiricalCov
  simp_rw [sub_mul,pratt_label_empirical_mean_sub]
  ring

theorem pratt_label_empirical_cov_sub_right (F G J : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeEmpiricalCov F (fun p=>G p-J p) u=
    prattLabelPrimeEmpiricalCov F G u-prattLabelPrimeEmpiricalCov F J u := by
  unfold prattLabelPrimeEmpiricalCov
  simp_rw [star_sub,mul_sub,pratt_label_empirical_mean_sub,star_sub]
  ring

theorem pratt_label_empirical_cov_mul_left (a : ℂ) (F G : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeEmpiricalCov (fun p=>a*F p) G u=a*prattLabelPrimeEmpiricalCov F G u := by
  unfold prattLabelPrimeEmpiricalCov
  simp_rw [mul_assoc,pratt_label_empirical_mean_mul]
  ring

theorem pratt_label_empirical_cov_mul_right (a : ℂ) (F G : ℕ→ℂ) (u : ℝ) :
    prattLabelPrimeEmpiricalCov F (fun p=>a*G p) u=star a*prattLabelPrimeEmpiricalCov F G u := by
  unfold prattLabelPrimeEmpiricalCov
  simp_rw [star_mul,show ∀ x y z : ℂ,x*(y*z)=z*(x*y) by intros; ring]
  rw [pratt_label_empirical_mean_mul,pratt_label_empirical_mean_mul,star_mul]
  ring

theorem pratt_label_empirical_cov_quotient_decompose (F G : ℕ→ℂ) (a b : ℂ) (u : ℝ) :
    prattLabelPrimeEmpiricalCov (fun p=>(a*F p-G p)/b) (fun p=>(a*F p-G p)/b) u =
      (b⁻¹*star b⁻¹)*
        (a*star a*prattLabelPrimeEmpiricalCov F F u+prattLabelPrimeEmpiricalCov G G u-
          a*prattLabelPrimeEmpiricalCov F G u-star a*prattLabelPrimeEmpiricalCov G F u) := by
  simp_rw [div_eq_mul_inv,show ∀ x : ℂ,x*b⁻¹=b⁻¹*x by intro x; ring]
  rw [pratt_label_empirical_cov_mul_left,pratt_label_empirical_cov_mul_right,
    pratt_label_empirical_cov_sub_left,pratt_label_empirical_cov_sub_right,
    pratt_label_empirical_cov_sub_right]
  simp_rw [pratt_label_empirical_cov_mul_left,pratt_label_empirical_cov_mul_right]
  ring

#print axioms pratt_label_empirical_cov_quotient_decompose
end
end Pratt
