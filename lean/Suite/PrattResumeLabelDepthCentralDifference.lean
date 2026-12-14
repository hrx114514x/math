import Suite.PrattResumeLabelDepthCentralTestMeans
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelNormalSecond : ℝ :=
  ∫ x : ℝ,prattLabelStandardNormalDensity x*x^2

theorem pratt_label_normal_second_nonneg : 0≤prattLabelNormalSecond :=
  integral_nonneg (fun x=>mul_nonneg (pratt_label_normal_density_nonneg x) (sq_nonneg _))

theorem pratt_label_poisson_central_test_difference (T : ℝ) (hT : 0<T)
    (f g : ℝ→ℂ) (N M a b : ℝ) (hF : ∀ x,‖f x‖≤N) (hG : ∀ x,‖g x‖≤M)
    (hD : ∀ x,‖f x-g x‖≤a+b*x^2) :
    ‖prattLabelPoissonCentralMean f T-prattLabelPoissonCentralMean g T‖≤a+b := by
  let X (j : ℕ) := ((j:ℝ)-T)/Real.sqrt T
  let P := prattLabelPoisson T
  let F (j : ℕ) := (P j:ℂ)*f (X j)
  let G (j : ℕ) := (P j:ℂ)*g (X j)
  have hPa (j : ℕ) : 0≤P j := (pratt_label_depth_poisson_mass T hT.le).1 j
  have hS := pratt_label_depth_poisson_hasSum T
  have hV := pratt_label_poisson_centered_variance_normalized T hT
  have hFS : Summable F := pratt_label_poisson_bounded_summable T hT.le f N hF
  have hGS : Summable G := pratt_label_poisson_bounded_summable T hT.le g M hG
  have hPt (j : ℕ) : ‖F j-G j‖≤a*P j+b*(P j*(X j)^2) := by
    unfold F G
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hPa j)]
    exact (mul_le_mul_of_nonneg_left (hD _) (hPa j)).trans_eq (by ring)
  have hNormSum : Summable (fun j=>‖F j-G j‖) := (hFS.sub hGS).norm
  change ‖(∑' j,F j)-(∑' j,G j)‖≤_
  rw [←hFS.tsum_sub hGS]
  refine (norm_tsum_le_tsum_norm hNormSum).trans ((hNormSum.tsum_le_tsum hPt
    ((hS.summable.mul_left a).add (hV.summable.mul_left b))).trans_eq ?_)
  rw [(hS.summable.mul_left a).tsum_add (hV.summable.mul_left b),tsum_mul_left,tsum_mul_left,
    hS.tsum_eq,hV.tsum_eq,mul_one,mul_one]

theorem pratt_label_normal_central_test_difference
    (f g : ℝ→ℂ) (hf : Continuous f) (hg : Continuous g)
    (N M a b : ℝ) (hF : ∀ x,‖f x‖≤N) (hG : ∀ x,‖g x‖≤M)
    (hD : ∀ x,‖f x-g x‖≤a+b*x^2) :
    ‖prattLabelNormalMean f-prattLabelNormalMean g‖≤a+b*prattLabelNormalSecond := by
  let D := prattLabelStandardNormalDensity
  let F (x : ℝ) := (D x:ℂ)*f x
  let G (x : ℝ) := (D x:ℂ)*g x
  have hD₀ := pratt_label_normal_density_nonneg
  have hFS : Integrable F := pratt_label_normal_bounded_integrable f hf N hF
  have hGS : Integrable G := pratt_label_normal_bounded_integrable g hg M hG
  have hPt (x : ℝ) : ‖F x-G x‖≤a*D x+b*(D x*x^2) := by
    unfold F G
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hD₀ x)]
    exact (mul_le_mul_of_nonneg_left (hD x) (hD₀ x)).trans_eq (by ring)
  change ‖(∫ x,F x)-(∫ x,G x)‖≤_
  rw [←integral_sub hFS hGS]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hFS.sub hGS).norm
    ((pratt_label_normal_density_integrable.const_mul a).add
      (pratt_label_normal_density_second_integrable.const_mul b)) hPt).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (pratt_label_normal_density_integrable.const_mul a)
    (pratt_label_normal_density_second_integrable.const_mul b),integral_const_mul,integral_const_mul,
    pratt_label_normal_density_mass,mul_one]
  rfl

#print axioms pratt_label_poisson_central_test_difference
#print axioms pratt_label_normal_central_test_difference
end
end Pratt
