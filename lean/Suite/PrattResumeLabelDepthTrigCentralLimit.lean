import Suite.PrattResumeLabelDepthCentralTestMeans
import Suite.PrattResumeLabelDepthTrigApprox
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_unit_wave_norm (v x : ℝ) :
    ‖Complex.exp (((v*x:ℝ):ℂ)*Complex.I)‖=1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem pratt_label_trig_test_bounded (R : ℝ) (a : ℤ→₀ℂ) (x : ℝ) :
    ‖prattTrigTest R a x‖≤∑ n∈a.support,‖a n‖ := by
  unfold prattTrigTest Finsupp.sum
  refine (norm_sum_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl (fun n hn=>by rw [norm_mul,pratt_label_unit_wave_norm,mul_one])

theorem pratt_label_trig_test_continuous (R : ℝ) (a : ℤ→₀ℂ) : Continuous (prattTrigTest R a) := by
  unfold prattTrigTest Finsupp.sum
  apply continuous_finset_sum
  intro n hn
  fun_prop

theorem pratt_label_poisson_central_trig_limit (R : ℝ) (a : ℤ→₀ℂ) :
    Tendsto (prattLabelPoissonCentralMean (prattTrigTest R a)) atTop
      (𝓝 (prattLabelNormalMean (prattTrigTest R a))) := by
  let w (n : ℤ) : ℝ := (n:ℝ)/(2*R/Real.pi)
  let E (n : ℤ) (x : ℝ) := Complex.exp (((w n*x:ℝ):ℂ)*Complex.I)
  have hP (T : ℝ) (hT : 0≤T) : prattLabelPoissonCentralMean (prattTrigTest R a) T =
      ∑ n∈a.support,a n*prattLabelPoissonCentralCF (w n) T := by
    unfold prattLabelPoissonCentralMean prattTrigTest Finsupp.sum
    simp_rw [Finset.mul_sum]
    have hS (n : ℤ) : Summable (fun j : ℕ=>(prattLabelPoisson T j:ℂ)*
        (a n*E n (((j:ℝ)-T)/Real.sqrt T))) := by
      exact pratt_label_poisson_bounded_summable T hT (fun x=>a n*E n x) ‖a n‖
        (fun x=>by unfold E; rw [norm_mul,pratt_label_unit_wave_norm,mul_one])
    rw [Summable.tsum_finsetSum (fun n _=>hS n)]
    apply Finset.sum_congr rfl
    intro n hn
    unfold prattLabelPoissonCentralCF E w
    rw [←tsum_mul_left]
    apply tsum_congr
    intro j
    have he : ((n:ℝ)/(2*R/Real.pi))*(((j:ℝ)-T)/Real.sqrt T)=
        (((n:ℝ)/(2*R/Real.pi))*((j:ℝ)-T))/Real.sqrt T := by ring
    rw [he]
    ring
  have hN : prattLabelNormalMean (prattTrigTest R a)=
      ∑ n∈a.support,a n*Complex.exp ((-((w n)^2/2):ℝ):ℂ) := by
    unfold prattLabelNormalMean prattTrigTest Finsupp.sum
    simp_rw [Finset.mul_sum]
    have hS (n : ℤ) : Integrable (fun x : ℝ=>(prattLabelStandardNormalDensity x:ℂ)*(a n*E n x)) := by
      exact pratt_label_normal_bounded_integrable (fun x=>a n*E n x) (by unfold E; fun_prop) ‖a n‖
        (fun x=>by unfold E; rw [norm_mul,pratt_label_unit_wave_norm,mul_one])
    rw [integral_finset_sum _ (fun n _=>hS n)]
    apply Finset.sum_congr rfl
    intro n hn
    have he (x : ℝ) : (prattLabelStandardNormalDensity x:ℂ)*(a n*E n x)=
        a n*(E n x*(prattLabelStandardNormalDensity x:ℂ)) := by ring
    simp_rw [he,integral_const_mul]
    exact congrArg (fun z : ℂ=>a n*z) (pratt_label_standard_normal_characteristic (w n))
  rw [hN]
  have H := tendsto_finset_sum a.support
    (fun n _=>(pratt_label_depth_poisson_central_characteristic (w n)).const_mul (a n))
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  exact (hP T hT).symm

#print axioms pratt_label_trig_test_bounded
#print axioms pratt_label_poisson_central_trig_limit
end
end Pratt
