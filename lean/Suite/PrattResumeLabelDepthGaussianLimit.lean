import Suite.PrattResumeLabelDepthGaussianConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 1300000

theorem pratt_label_depth_gaussian_window_tendsto (W k L : ℝ)
    (hW : 0≤W) (hk : 0<k) (hL : 0≤L)
    (f : ℝ→ℝ) (hf : Tendsto f (𝓝 0) (𝓝 0))
    (hF : ∀ t∈Icc (-W) W, 0≤f t ∧ f t≤L)
    (hI : ∀ u>0,IntervalIntegrable (fun t=>f t*Real.exp (-u*k*t^2)) volume (-W) W) :
    Tendsto (fun u=>Real.sqrt u*(∫ t in -W..W,f t*Real.exp (-u*k*t^2))) atTop (𝓝 0) := by
  have hWW : -W≤W := by linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    apply Eventually.of_forall
    intro u
    exact ha.trans_le (mul_nonneg (Real.sqrt_nonneg _) (intervalIntegral.integral_nonneg hWW
      (fun t ht=>mul_nonneg (hF t ht).1 (Real.exp_pos _).le)))
  · intro b hb
    let R := Real.sqrt (Real.pi/k)
    let ε := b/(2*(R+1))
    have hR : 0≤R := by unfold R; positivity
    have hε : 0<ε := by unfold ε; positivity
    have hεb : ε*R<b/2 := by
      unfold ε
      rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity : 0<2*(R+1)) (by norm_num)]
      nlinarith only [hb]
    have hSmall : ∀ᶠ t : ℝ in 𝓝 0,f t<ε := hf.eventually (eventually_lt_nhds hε)
    obtain ⟨d,hd,HD⟩ := Metric.mem_nhds_iff.mp hSmall
    have hNear (t : ℝ) (ht : |t|<d) : f t≤ε :=
      (HD (by simpa [Metric.mem_ball,Real.dist_eq] using ht)).le
    have hDecay : Tendsto (fun u : ℝ=>(2*W*L)*Real.sqrt u*Real.exp (-u*k*d^2)) atTop (𝓝 0) := by
      have HH := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (k*d^2) (by positivity)
      have H := tendsto_const_nhds.mul HH (a:=2*W*L)
      simp only [mul_zero] at H
      refine H.congr' (Eventually.of_forall (fun u=>?_))
      dsimp only
      rw [Real.sqrt_eq_rpow,show -u*k*d^2=-(k*d^2)*u by ring]
      ring
    filter_upwards [eventually_gt_atTop (0:ℝ),hDecay.eventually (eventually_lt_nhds (by linarith : 0<b/2))]
      with u hu hB
    have H := pratt_label_depth_gaussian_window_bound W d u k L ε hW hd hu hk hL hε.le
      f (hI u hu) (fun t ht=>(hF t ht).2) hNear
    change _≤ε*R+_ at H
    exact H.trans_lt (by linarith)

#print axioms pratt_label_depth_gaussian_window_tendsto
end
end Pratt
