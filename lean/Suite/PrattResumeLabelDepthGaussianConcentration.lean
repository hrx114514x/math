import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace Pratt
open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_depth_gaussian_window_bound (W d u k L ε : ℝ)
    (hW : 0≤W) (hd : 0<d) (hu : 0<u) (hk : 0<k) (hL : 0≤L) (hε : 0≤ε)
    (f : ℝ→ℝ) (hI : IntervalIntegrable (fun t=>f t*Real.exp (-u*k*t^2)) volume (-W) W)
    (hF : ∀ t∈Icc (-W) W, f t≤L)
    (hNear : ∀ t, |t|<d→f t≤ε) :
    Real.sqrt u*(∫ t in -W..W,f t*Real.exp (-u*k*t^2))≤
      ε*Real.sqrt (Real.pi/k)+(2*W*L)*Real.sqrt u*Real.exp (-u*k*d^2) := by
  let a := u*k
  let g (θ : ℝ) := Real.exp (-a*θ^2)
  let c := L*Real.exp (-a*d^2)
  have ha : 0<a := mul_pos hu hk
  have hWW : -W≤W := by linarith
  have hgI : Integrable g := integrable_exp_neg_mul_sq ha
  have hgII : IntervalIntegrable g volume (-W) W := hgI.intervalIntegrable
  have hC : IntervalIntegrable (fun _ : ℝ=>c) volume (-W) W := intervalIntegrable_const
  have hBound (θ : ℝ) (hθ : θ∈Icc (-W) W) : f θ*g θ≤ε*g θ+c := by
    have hg : 0≤g θ := (Real.exp_pos _).le
    have hc : 0≤c := mul_nonneg hL (Real.exp_pos _).le
    by_cases H : |θ|<d
    · exact (mul_le_mul_of_nonneg_right (hNear θ H) hg).trans (le_add_of_nonneg_right hc)
    · have hθs : d^2≤θ^2 := by
        have hh := pow_le_pow_left₀ hd.le (le_of_not_gt H) 2
        rwa [sq_abs] at hh
      have hG : g θ≤Real.exp (-a*d^2) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hθs (neg_nonpos.mpr ha.le))
      exact ((mul_le_mul (hF θ hθ) hG hg hL).trans (le_add_of_nonneg_left (mul_nonneg hε hg)))
  have hI' : IntervalIntegrable (fun t=>f t*g t) volume (-W) W := by
    simpa only [g,a,neg_mul] using hI
  have hPoint := intervalIntegral.integral_mono_on hWW hI' ((hgII.const_mul ε).add hC) hBound
  have hFull : (∫ t in -W..W,g t)≤Real.sqrt (Real.pi/a) := by
    rw [intervalIntegral.integral_of_le hWW,←integral_gaussian a]
    exact setIntegral_le_integral hgI (Eventually.of_forall (fun _=> (Real.exp_pos _).le))
  have hIneq : (∫ t in -W..W,f t*g t)≤ε*Real.sqrt (Real.pi/a)+(2*W)*c := by
    rw [intervalIntegral.integral_add (hgII.const_mul ε) hC,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,show W - -W=2*W by ring] at hPoint
    exact hPoint.trans (add_le_add_right (mul_le_mul_of_nonneg_left hFull hε) _)
  have hRoot : Real.sqrt u*Real.sqrt (Real.pi/a)=Real.sqrt (Real.pi/k) := by
    rw [←Real.sqrt_mul hu.le]
    congr 1
    unfold a
    field_simp [hu.ne',hk.ne']
    ring
  have hEq : Real.sqrt u*(ε*Real.sqrt (Real.pi/a)+2*W*c)=
      ε*Real.sqrt (Real.pi/k)+(2*W*L)*Real.sqrt u*Real.exp (-u*k*d^2) := by
    rw [mul_add,show Real.sqrt u*(ε*Real.sqrt (Real.pi/a))=
      ε*(Real.sqrt u*Real.sqrt (Real.pi/a)) by ring,hRoot]
    unfold c a
    rw [neg_mul]
    ring
  simpa only [g,a,neg_mul] using
    (mul_le_mul_of_nonneg_left hIneq (Real.sqrt_nonneg u)).trans_eq hEq

#print axioms pratt_label_depth_gaussian_window_bound
end
end Pratt
