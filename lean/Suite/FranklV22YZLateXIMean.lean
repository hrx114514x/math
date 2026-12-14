import Suite.FranklV22YZLatePhysicalBinomialReserve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FranklV22YZLateXIMean
open Real Set
open FranklV22YZLatePhysicalBinomialReserve (xi xiMixed)

private theorem log_ratio_tangent {c d m : ℝ} (hc : 0<c) (hd : 0<d) (cd : c+d=1)
    (mI : m∈Ioo (0:ℝ) 1) :
    log (c+d*m) ≤ (d*m/(c+d*m))*log m := by
  let k := d*m/(c+d*m)
  let F := fun x : ℝ=>log (c+d*x)-k*log x
  have M : 0<c+d*m := add_pos hc (mul_pos hd mI.1)
  have D (x : ℝ) (xI : x∈Icc m 1) :
      HasDerivAt F (d/(c+d*x)-k/x) x := by
    have X : 0<x := mI.1.trans_le xI.1
    have P : 0<c+d*x := add_pos hc (mul_pos hd X)
    have H := ((hasDerivAt_const x c).add ((hasDerivAt_id x).const_mul d)).log P.ne'
    have L := (hasDerivAt_log X.ne').const_mul k
    convert H.sub L using 1
    simp only [id_eq,zero_add,mul_one,div_eq_mul_inv]
  have N (x : ℝ) (xI : x∈Icc m 1) : 0≤d/(c+d*x)-k/x := by
    have X : 0<x := mI.1.trans_le xI.1
    have P : 0<c+d*x := add_pos hc (mul_pos hd X)
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ X P).2
    dsimp [k]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ M).2
    nlinarith only [mul_nonneg (mul_nonneg hc.le hd.le) (sub_nonneg.mpr xI.1)]
  have Finc : MonotoneOn F (Icc m 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x E=>(D x E).continuousAt.continuousWithinAt
    · exact fun x E=>(D x (interior_subset E)).differentiableAt.differentiableWithinAt
    · intro x E
      have H := interior_subset E
      rw [(D x H).deriv]
      exact N x H
  have B := Finc ⟨le_rfl,mI.2.le⟩ ⟨mI.2.le,le_rfl⟩ mI.2.le
  have F1 : F 1=0 := by simp [F,cd]
  rw [F1] at B
  exact sub_nonpos.mp B

noncomputable def slopeRatio (a m : ℝ) :=
  log (2*a+(1-2*a)*m)/log m

private theorem xi_eq_ratio (a m : ℝ) (A : a∈Ioo (0:ℝ) (1/2))
    (M : m∈Ioo (0:ℝ) 1) : xi a m=(1+slopeRatio a m)/2 := by
  have P : 0<2*a+(1-2*a)*m := add_pos (mul_pos (by norm_num) A.1)
    (mul_pos (by linarith [A.2]) M.1)
  have Q : log m≠0 := (log_neg M.1 M.2).ne
  unfold xi slopeRatio
  rw [show m*m+2*a*m*(1-m)=m*(2*a+(1-2*a)*m) by ring,
    log_mul M.1.ne' P.ne',log_mul M.1.ne' M.1.ne']
  field_simp [Q] <;> ring_nf <;> simp

theorem xi_actual_mean_monotone (a : ℝ) (A : a∈Ioo (0:ℝ) (1/2)) :
    MonotoneOn (xi a) (Ioo (0:ℝ) 1) := by
  let c := 2*a
  let d := 1-2*a
  have CP : 0<c := mul_pos (by norm_num) A.1
  have DP : 0<d := by dsimp [d]; linarith [A.2]
  have CD : c+d=1 := by simp [c,d]
  have R : MonotoneOn (slopeRatio a) (Ioo (0:ℝ) 1) := by
    have H (m : ℝ) (M : m∈Ioo (0:ℝ) 1) :
        HasDerivAt (slopeRatio a)
          ((d/(c+d*m)*log m-log (c+d*m)/m)/(log m)^2) m := by
      have P : 0<c+d*m := add_pos CP (mul_pos DP M.1)
      have H1 := ((hasDerivAt_const m c).add ((hasDerivAt_id m).const_mul d)).log P.ne'
      have H2 := hasDerivAt_log M.1.ne'
      convert H1.div H2 (log_neg M.1 M.2).ne using 1
      simp only [id_eq,zero_add,mul_one,div_eq_mul_inv]
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun z hz=>(H z hz).continuousAt.continuousWithinAt
    · exact fun z hz=>(H z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have Z := interior_subset hz
      rw [(H z Z).deriv]
      have E := log_ratio_tangent CP DP CD Z
      have F := div_le_div_of_nonneg_right E Z.1.le
      have G : (d*z/(c+d*z)*log z)/z=d/(c+d*z)*log z := by
        have P := add_pos CP (mul_pos DP Z.1)
        field_simp [Z.1.ne',P.ne'] <;> ring
      rw [G] at F
      exact div_nonneg (sub_nonneg.mpr F) (sq_nonneg _)
  intro m M n N mn
  rw [xi_eq_ratio a m A M,xi_eq_ratio a n A N]
  exact div_le_div_of_nonneg_right (add_le_add_left (R M N mn) _) (by norm_num)

theorem mixed_xi_actual_mean_monotone : MonotoneOn xiMixed (Ioo (0:ℝ) 1) := by
  intro m M n N mn
  have B := xi_actual_mean_monotone (1/4) (by norm_num) M N mn
  have C := xi_actual_mean_monotone (1/8) (by norm_num) M N mn
  unfold xiMixed
  exact add_le_add (mul_le_mul_of_nonneg_left B (by norm_num)) (mul_le_mul_of_nonneg_left C (by norm_num))

end FranklV22YZLateXIMean
#print axioms FranklV22YZLateXIMean.mixed_xi_actual_mean_monotone
