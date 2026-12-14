import Suite.PrattResumeLabelDepthPoisson
import Suite.PrattResumeLabelDepthFourierInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Interval Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_depth_poisson_fourier_inversion (T : ℝ) (hT : 0≤T) (j : ℕ) :
    (∫ θ in (0:ℝ)..2*Real.pi,
      Complex.exp (-(j:ℂ)*(θ:ℂ)*Complex.I)*
        Complex.exp ((T:ℂ)*(Complex.exp ((θ:ℂ)*Complex.I)-1)))=
      ((2*Real.pi:ℝ):ℂ)*(prattLabelPoisson T j:ℂ) := by
  let B := 2*Real.pi
  have hB : 0≤B := by unfold B; positivity
  let μ := volume.restrict (Ioc (0:ℝ) B)
  letI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let f (n : ℕ) (θ : ℝ) := Complex.exp ((((n:ℤ)-(j:ℤ):ℤ):ℂ)*(θ:ℂ)*Complex.I)*
    (prattLabelPoisson T n:ℂ)
  have hMass (n : ℕ) : 0≤prattLabelPoisson T n := (pratt_label_depth_poisson_mass T hT).1 n
  have hNorm (n : ℕ) (θ : ℝ) : ‖f n θ‖=prattLabelPoisson T n := by
    have hE : ‖Complex.exp ((((n:ℤ)-(j:ℤ):ℤ):ℂ)*(θ:ℂ)*Complex.I)‖=1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re,Complex.mul_im]
    unfold f
    rw [norm_mul,hE,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hMass n)]
  have hI (n : ℕ) : Integrable (f n) μ := by
    have hM : AEStronglyMeasurable (f n) μ := by
      unfold f
      exact ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).mul continuous_const).aestronglyMeasurable
    apply (integrable_norm_iff hM).mp
    simp_rw [hNorm]
    exact integrable_const _
  have hP : HasSum (prattLabelPoisson T) 1 := by
    have e := (NormedSpace.expSeries_div_hasSum_exp ℝ T).mul_left (Real.exp (-T))
    rw [←Real.exp_eq_exp_ℝ,←Real.exp_add,neg_add_cancel,Real.exp_zero] at e
    exact e.congr (fun n=>by unfold prattLabelPoisson; ring)
  have hSum : Summable (fun n : ℕ=>∫ θ, ‖f n θ‖ ∂μ) := by
    have he (n : ℕ) : (∫ θ,‖f n θ‖ ∂μ)=B*prattLabelPoisson T n := by
      simp only [hNorm,integral_const,smul_eq_mul]
      unfold μ Measure.real
      rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hB]
    simp_rw [he]
    exact hP.summable.mul_left B
  have hFn (θ : ℝ) :
      Complex.exp (-(j:ℂ)*(θ:ℂ)*Complex.I)*
        Complex.exp ((T:ℂ)*(Complex.exp ((θ:ℂ)*Complex.I)-1))=∑' n,f n θ := by
    rw [←pratt_label_depth_poisson_generating,←tsum_mul_left]
    apply tsum_congr
    intro n
    unfold f
    rw [←Complex.exp_nat_mul]
    rw [show Complex.exp (-(j:ℂ)*(θ:ℂ)*Complex.I)*
      ((prattLabelPoisson T n:ℂ)*Complex.exp ((n:ℂ)*((θ:ℂ)*Complex.I)))=
      (Complex.exp (-(j:ℂ)*(θ:ℂ)*Complex.I)*Complex.exp ((n:ℂ)*((θ:ℂ)*Complex.I)))*
        (prattLabelPoisson T n:ℂ) by ring,←Complex.exp_add]
    congr 2
    push_cast
    ring
  have hTerm (n : ℕ) : (∫ θ, f n θ ∂μ)=
      if n=j then (B:ℂ)*(prattLabelPoisson T j:ℂ) else 0 := by
    unfold μ
    rw [←intervalIntegral.integral_of_le hB]
    unfold f
    rw [intervalIntegral.integral_mul_const]
    change (∫ θ in (0:ℝ)..2*Real.pi,Complex.exp ((((n:ℤ)-(j:ℤ):ℤ):ℂ)*(θ:ℂ)*Complex.I))*
      (prattLabelPoisson T n:ℂ)=_
    rw [pratt_label_integer_phase_integral]
    by_cases H : n=j
    · subst n
      simp [B]
    · have hne : (n:ℤ)-(j:ℤ)≠0 := by omega
      simp [H,hne]
  simp_rw [hFn]
  change (∫ θ in (0:ℝ)..B,∑' n,f n θ)=_
  rw [intervalIntegral.integral_of_le hB]
  change (∫ θ,∑' n,f n θ ∂μ)=_
  rw [←integral_tsum_of_summable_integral_norm hI hSum]
  simp_rw [hTerm]
  rw [tsum_eq_single j]
  · simp [B]
  · intro n hn
    simp [hn]

#print axioms pratt_label_depth_poisson_fourier_inversion
end
end Pratt
