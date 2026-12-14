import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Suite.FranklV10MaskedCurvature
namespace FranklV22YZEarlyTangent
open Real Set
theorem log1p_cubic_lower (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    q-q^2/2+q^3/6 ≤ log (1+q) := by
  let F := fun x : ℝ => log (1+x)-x+x^2/2-x^3/6
  have D (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      HasDerivAt F (x^2*(1-x)/(2*(1+x))) x := by
    have h := (((((hasDerivAt_id x).const_add 1).log (show 1+x≠0 by linarith [hx.1])).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub (((hasDerivAt_id x).pow 3).div_const 6)
    convert h using 1
    simp only [id_eq]
    field_simp [show 1+x≠0 by linarith [hx.1]]
    ring
  have hm : MonotoneOn F (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (D x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (D x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0:ℝ) 1 := interior_subset hx
      rw [(D x hx').deriv]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx'.2)) (by linarith [hx'.1])
  have h := hm (by norm_num : (0:ℝ) ∈ Icc 0 1) hq hq.1
  unfold F at h
  norm_num at h
  linarith
theorem log1m_quadratic_lower (q : ℝ) (hq : q ∈ Ico (0:ℝ) 1) :
    q^2/2 ≤ q+(1-q)*log (1-q) := by
  let F := fun x : ℝ => x+(1-x)*log (1-x)-x^2/2
  have D (x : ℝ) (hx : x∈Ico (0:ℝ) 1) :
      HasDerivAt F (-log (1-x)-x) x := by
    have h₀ := (hasDerivAt_id x).const_sub 1
    have h := ((hasDerivAt_id x).add (h₀.mul (h₀.log (show 1-x≠0 by linarith [hx.2])))).sub
      (((hasDerivAt_id x).pow 2).div_const 2)
    convert h using 1
    simp only [id_eq]
    field_simp [show 1-x≠0 by linarith [hx.2]]
    ring
  have hm : MonotoneOn F (Ico (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun x hx => (D x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (D x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ico (0:ℝ) 1 := interior_subset hx
      rw [(D x hx').deriv]
      have H := Real.log_le_sub_one_of_pos (show 0<1-x by linarith [hx'.2])
      linarith
  have h := hm (by norm_num : (0:ℝ) ∈ Ico 0 1) hq hq.1
  unfold F at h
  norm_num at h
  linarith
/-- Exact positive denominator of the raw B.9 early tangent, with a
uniform analytic margin that applies to every source rectangle. -/
theorem original_tangent_denominator (q : ℝ) (hq : q∈Ioo (0:ℝ) 1) :
    q^2/6 ≤ -log (1-q)+log (1-q^2)/q := by
  have h1 := log1p_cubic_lower q ⟨hq.1.le,hq.2.le⟩
  have h2 := log1m_quadratic_lower q ⟨hq.1.le,hq.2⟩
  rw [show 1-q^2=(1-q)*(1+q) by ring, Real.log_mul
      (show 1-q≠0 by linarith [hq.2]) (show 1+q≠0 by linarith [hq.1])]
  have H : q^3/6 ≤ log (1+q)+(1-q)*log (1-q) := by linarith
  calc
    _ = (q^3/6)/q := by field_simp [hq.1.ne']; ring
    _ ≤ (log (1+q)+(1-q)*log (1-q))/q := div_le_div_of_nonneg_right H hq.1.le
    _ = _ := by field_simp [hq.1.ne']; ring
open FranklV10MaskedConstants FranklV10MaskedCurvature
noncomputable def A0 (p : ℝ) := bitEntropy p/p
theorem A0_derivative (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt A0 (log (1-p)/p^2) p := by
  have h := (bitEntropy_deriv hp.1 hp.2).div (hasDerivAt_id p) hp.1.ne'
  convert h using 1
  unfold entropySlope bitEntropy FranklV10Coupling.entropyTerm
  simp only [id_eq]
  ring
theorem original_contrast_derivative_bound (q m : ℝ) (hm : 0<m) (hmq : m≤q) (hq : q<1) :
    m*(A0 (q*m)-A0 (q^2)) ≤ m*q*(q-m)*(-log (1-q^2)/(q*m)^2) := by
  have hq0 : 0<q := hm.trans_le hmq
  rcases eq_or_lt_of_le hmq with rfl|hmq
  · simp [pow_two]
  have hl : 0<q*m := mul_pos hq0 hm
  have hr : q^2<1 := by nlinarith [mul_pos hq0 (sub_pos.mpr hq)]
  have hlt : q*m<q^2 := by nlinarith [mul_pos hq0 (sub_pos.mpr hmq)]
  have hcont : ContinuousOn A0 (Icc (q*m) (q^2)) := fun x hx =>
    (A0_derivative x ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ A0 (Ioo (q*m) (q^2)) := fun x hx =>
    (A0_derivative x ⟨hl.trans hx.1,hx.2.trans hr⟩).differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope A0 hlt hcont hdiff
  have hx' : x∈Ioo (0:ℝ) 1 := ⟨hl.trans hx.1,hx.2.trans hr⟩
  rw [(A0_derivative x hx').deriv] at he
  have he' := (eq_div_iff (sub_pos.mpr hlt).ne').1 he
  have hn : -log (1-x) ≤ -log (1-q^2) := by
    apply neg_le_neg
    apply Real.strictMonoOn_log.monotoneOn (show 1-q^2 ∈ Ioi 0 from sub_pos.mpr hr)
      (show 1-x ∈ Ioi 0 from sub_pos.mpr hx'.2)
    linarith [hx.2]
  have hs : (q*m)^2 ≤ x^2 := pow_le_pow_left₀ hl.le hx.1.le _
  have hrlog : 0 ≤ -log (1-q^2) := neg_nonneg.mpr
    (Real.log_nonpos (sub_pos.mpr hr).le (by nlinarith [sq_nonneg q]))
  have H : -log (1-x)/x^2 ≤ -log (1-q^2)/(q*m)^2 :=
    (div_le_div_of_nonneg_right hn (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left hrlog (sq_pos_of_pos hl) hs)
  have D : A0 (q*m)-A0 (q^2) = (-log (1-x)/x^2)*(q^2-q*m) := by rw [neg_div,neg_mul]; linarith
  rw [D]
  have HH := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H (sub_nonneg.mpr hlt.le)) hm.le
  convert HH using 1
  ring
end FranklV22YZEarlyTangent
#print axioms FranklV22YZEarlyTangent.original_tangent_denominator
#print axioms FranklV22YZEarlyTangent.original_contrast_derivative_bound
