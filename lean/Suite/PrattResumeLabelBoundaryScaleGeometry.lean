import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Pratt
noncomputable section
set_option maxHeartbeats 1900000

theorem pratt_label_boundary_scale_geometry (X Q M : ℕ) (B : ℝ)
    (hX : 0<X) (hQ : 0<Q) (hM : 0<M) (hB : 10<B)
    (hLo : X≤4*M*Q) (hHi : M*Q≤2*X) :
    let U := Real.log (X:ℝ)
    let ell := Real.log (Q:ℝ)
    let v := Real.log (M:ℝ)
    65536≤U → 2*(10000+Real.exp 2)≤U → 1≤Real.log U →
    B*Real.log U≤v → v≤2*Real.sqrt U →
    Real.exp (10000+Real.exp 2)≤(Q:ℝ) ∧
      1<Real.log ell ∧ U/2≤ell ∧ ell≤U ∧ v≤2*ell ∧
      1≤10*Real.log U ∧ 10*Real.log U≤ell/4 ∧
      (M:ℝ)*(Q:ℝ)≤2*(X:ℝ) ∧ 2*Q≤X := by
  dsimp only
  intro hU hU' hLogU hvLo hvHi
  let U := Real.log (X:ℝ)
  let ell := Real.log (Q:ℝ)
  let v := Real.log (M:ℝ)
  have hX₀ : (0:ℝ)<X := by exact_mod_cast hX
  have hQ₀ : (0:ℝ)<Q := by exact_mod_cast hQ
  have hM₀ : (0:ℝ)<M := by exact_mod_cast hM
  have hU₀ : 0<U := by unfold U; linarith
  have hR : 256≤Real.sqrt U := (Real.le_sqrt (by norm_num) hU₀.le).mpr (by norm_num; exact hU)
  have hR₂ := Real.sq_sqrt hU₀.le
  have hVbound : 2*Real.sqrt U≤U/4 := by
    have H := mul_nonneg (Real.sqrt_nonneg U) (show 0≤Real.sqrt U-8 by linarith)
    nlinarith
  have hvU : v≤U/4 := hvHi.trans hVbound
  have hLog₄ : Real.log 4≤3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hLower : U≤Real.log 4+v+ell := by
    have H := Real.log_le_log hX₀ (by exact_mod_cast hLo : (X:ℝ)≤4*(M:ℝ)*(Q:ℝ))
    rw [Real.log_mul (by positivity : (4:ℝ)*(M:ℝ)≠0) hQ₀.ne',
      Real.log_mul (by norm_num : (4:ℝ)≠0) hM₀.ne'] at H
    exact H
  have hEll : U/2≤ell := by change 65536≤U at hU; linarith
  have hEll₀ : 0<ell := by linarith
  have hEllLarge : 10000+Real.exp 2≤ell := by change 2*(10000+Real.exp 2)≤U at hU'; linarith
  have hEllLog : 1<Real.log ell := by
    have H := Real.log_le_log (Real.exp_pos 2) (by linarith : Real.exp 2≤ell)
    rw [Real.log_exp] at H
    linarith
  have hMQ : (M:ℝ)*(Q:ℝ)≤2*(X:ℝ) := by exact_mod_cast hHi
  have hMLarge : (4:ℝ)≤M := by
    have H : (10:ℝ)≤v := by
      exact ((show (10:ℝ)≤B by linarith).trans (le_mul_of_one_le_right (show 0≤B by linarith) hLogU)).trans hvLo
    have HM := Real.exp_le_exp.mpr H
    unfold v at HM
    rw [Real.exp_log hM₀] at HM
    exact (by linarith [Real.add_one_le_exp (10:ℝ)] : (4:ℝ)≤Real.exp 10).trans HM
  have hQX : (2*Q:ℕ)≤X := by
    have H := (mul_le_mul_of_nonneg_right hMLarge hQ₀.le).trans hMQ
    exact_mod_cast (show (2:ℝ)*(Q:ℝ)≤X by linarith)
  have hEllUp : ell≤U := Real.log_le_log hQ₀ (by exact_mod_cast (show Q≤X by omega))
  have hHMax : 10*Real.log U≤ell/4 := by
    have H := Real.log_le_rpow_div hU₀.le (by norm_num : (0:ℝ)<1/2)
    rw [←Real.sqrt_eq_rpow] at H
    have H' : 20*Real.sqrt U≤U/8 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg U) (show 0≤Real.sqrt U-160 by linarith)]
    linarith
  refine ⟨(Real.exp_le_exp.mpr hEllLarge).trans_eq (Real.exp_log hQ₀),hEllLog,hEll,hEllUp,
    by linarith,by change 1≤Real.log U at hLogU; linarith,hHMax,hMQ,hQX⟩

#print axioms pratt_label_boundary_scale_geometry
end
end Pratt
