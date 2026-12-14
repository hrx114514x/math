import Suite.PrattResumeLabelDepthGaussianCharacteristic
import Suite.PrattResumeLabelDepthPoissonCentralCharacteristic
import Suite.PrattResumeLabelDepthPoissonMoments
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2300000

def prattLabelPoissonCentralMean (f : ℝ→ℂ) (T : ℝ) : ℂ :=
    ∑' j, (prattLabelPoisson T j:ℂ)*f (((j:ℝ)-T)/Real.sqrt T)

def prattLabelNormalMean (f : ℝ→ℂ) : ℂ :=
    ∫ x : ℝ, (prattLabelStandardNormalDensity x:ℂ)*f x

theorem pratt_label_normal_density_nonneg (x : ℝ) : 0≤prattLabelStandardNormalDensity x := by
  unfold prattLabelStandardNormalDensity
  positivity

theorem pratt_label_normal_density_integrable :
    Integrable prattLabelStandardNormalDensity := by
  unfold prattLabelStandardNormalDensity
  have H := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).div_const (Real.sqrt (2*Real.pi))
  convert H using 1
  funext x
  congr 2
  ring

theorem pratt_label_normal_density_mass :
    (∫ x : ℝ,prattLabelStandardNormalDensity x)=1 := by
  unfold prattLabelStandardNormalDensity
  rw [integral_div]
  have he : (fun x : ℝ=>Real.exp (-(x^2/2)))=fun x=>Real.exp (-(1/2:ℝ)*x^2) := by
    funext x
    congr 1
    ring
  rw [he,integral_gaussian,show Real.pi/(1/2:ℝ)=2*Real.pi by ring]
  exact div_self (Real.sqrt_pos.mpr (by positivity)).ne'

theorem pratt_label_normal_density_second_integrable :
    Integrable (fun x : ℝ=>prattLabelStandardNormalDensity x*x^2) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=2) (by norm_num) (by norm_num)).div_const
    (Real.sqrt (2*Real.pi))
  convert h using 1
  funext x
  rw [Real.rpow_two]
  unfold prattLabelStandardNormalDensity
  rw [show -(x^2/2)= -(1/2:ℝ)*x^2 by ring]
  ring

theorem pratt_label_poisson_centered_variance_normalized (T : ℝ) (hT : 0<T) :
    HasSum (fun j : ℕ=>prattLabelPoisson T j*(((j:ℝ)-T)/Real.sqrt T)^2) 1 := by
  have h := (pratt_label_depth_poisson_variance T).mul_left (T⁻¹)
  rw [inv_mul_cancel₀ hT.ne'] at h
  have he : (fun j : ℕ=>T⁻¹*(((j:ℝ)-T)^2*prattLabelPoisson T j))=
      (fun j : ℕ=>prattLabelPoisson T j*(((j:ℝ)-T)/Real.sqrt T)^2) := by
    funext j
    rw [div_pow,Real.sq_sqrt hT.le]
    ring
  rwa [he] at h

theorem pratt_label_poisson_bounded_summable (T : ℝ) (hT : 0≤T)
    (f : ℝ→ℂ) (N : ℝ) (hF : ∀ x,‖f x‖≤N) :
    Summable (fun j : ℕ=>(prattLabelPoisson T j:ℂ)*f (((j:ℝ)-T)/Real.sqrt T)) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>?_ ) 
    ((pratt_label_depth_poisson_hasSum T).summable.mul_left N)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((pratt_label_depth_poisson_mass T hT).1 j)]
  exact (mul_le_mul_of_nonneg_left (hF _) ((pratt_label_depth_poisson_mass T hT).1 j)).trans_eq (mul_comm _ _)

theorem pratt_label_normal_bounded_integrable (f : ℝ→ℂ) (hf : Continuous f)
    (N : ℝ) (hF : ∀ x,‖f x‖≤N) :
    Integrable (fun x : ℝ=>(prattLabelStandardNormalDensity x:ℂ)*f x) := by
  refine (pratt_label_normal_density_integrable.mul_const N).mono'
    ((Complex.continuous_ofReal.measurable.comp ?_).mul hf.measurable).aestronglyMeasurable
    (Eventually.of_forall (fun x=>?_))
  · unfold prattLabelStandardNormalDensity
    fun_prop
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pratt_label_normal_density_nonneg x)]
    exact mul_le_mul_of_nonneg_left (hF x) (pratt_label_normal_density_nonneg x)

#print axioms pratt_label_normal_density_mass
#print axioms pratt_label_normal_density_second_integrable
#print axioms pratt_label_poisson_centered_variance_normalized
#print axioms pratt_label_poisson_bounded_summable
#print axioms pratt_label_normal_bounded_integrable
end
end Pratt
