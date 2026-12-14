import Suite.FranklV10MaskedKLCoeff

namespace FranklV10MaskedKLDefect
open Set Real FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCurvature FranklV10MaskedKLCoeff
noncomputable section

def bernKL (s u : ℝ) := -bitEntropy u-u*log s-(1-u)*log (1-s)
def bernKL' (s u : ℝ) := -entropySlope u-log s+log (1-s)
def klDefect (s t u : ℝ) := KLk s t*bernKL s u-bernKL (t*s) (t*u)
def klDefect' (s t u : ℝ) := KLk s t*bernKL' s u-t*bernKL' (t*s) (t*u)

theorem bernKL_derivative {s u : ℝ} (hu : 0<u) (hu' : u<1) :
    HasDerivAt (bernKL s) (bernKL' s u) u := by
  have ha := (bitEntropy_deriv hu hu').neg
  have hb := (hasDerivAt_id u).mul_const (log s)
  have hc := ((hasDerivAt_id u).const_sub 1).mul_const (log (1-s))
  convert (ha.sub hb).sub hc using 1
  simp [bernKL']

theorem bernKL_prime_derivative {s u : ℝ} (hu : 0<u) (hu' : u<1) :
    HasDerivAt (bernKL' s) (1/(u*(1-u))) u := by
  have hh := (((entropySlope_deriv hu hu').neg).sub_const (log s)).add_const (log (1-s))
  simpa only [bernKL',neg_neg] using hh

theorem klDefect_derivative {s t u : ℝ} (ht : 0<t) (ht' : t≤1) (hu : 0<u) (hu' : u<1) :
    HasDerivAt (klDefect s t) (klDefect' s t u) u := by
  have htu := mul_pos ht hu
  have htu' := (mul_le_of_le_one_left hu.le ht').trans_lt hu'
  have hlin : HasDerivAt (fun x : ℝ => t*x) t u := by simpa using (hasDerivAt_id u).const_mul t
  have h1 := (bernKL_derivative (s := s) hu hu').const_mul (KLk s t)
  have h2 := (bernKL_derivative (s := t*s) htu htu').comp u hlin
  convert h1.sub h2 using 1
  unfold klDefect'
  ring

theorem klDefect_prime_derivative {s t u : ℝ} (ht : 0<t) (ht' : t≤1) (hu : 0<u) (hu' : u<1) :
    HasDerivAt (klDefect' s t) ((KLk s t-KLratio u t)/(u*(1-u))) u := by
  have htu := mul_pos ht hu
  have htu' := (mul_le_of_le_one_left hu.le ht').trans_lt hu'
  have hlin : HasDerivAt (fun x : ℝ => t*x) t u := by simpa using (hasDerivAt_id u).const_mul t
  have h1 := (bernKL_prime_derivative (s := s) hu hu').const_mul (KLk s t)
  have h2 := ((bernKL_prime_derivative (s := t*s) htu htu').comp u hlin).const_mul t
  convert h1.sub h2 using 1
  unfold KLratio
  field_simp [ht.ne',hu.ne',(sub_pos.mpr hu').ne',(sub_pos.mpr htu').ne'] <;> ring

theorem klDefect_continuous (s t : ℝ) : Continuous (klDefect s t) := by
  have hb : Continuous bitEntropy :=
    entropyTerm_continuous.add (entropyTerm_continuous.comp (continuous_const.sub continuous_id))
  have he (s : ℝ) : Continuous (bernKL s) :=
    (hb.neg.sub (continuous_id.mul continuous_const)).sub
      ((continuous_const.sub continuous_id).mul continuous_const)
  exact (continuous_const.mul (he s)).sub ((he (t*s)).comp (continuous_const.mul continuous_id))

theorem klDefect_zero {s t : ℝ} (hs : 0<s) (hs' : s<1) : klDefect s t 0=0 := by
  have hn : log (1-s)≠0 := (log_neg (sub_pos.mpr hs') (by linarith)).ne
  unfold klDefect KLk bernKL bitEntropy entropyTerm
  simp [log_one,mul_comm s t]
  field_simp

theorem klDefect_at_s (s t : ℝ) : klDefect s t s=0 := by
  have he (x : ℝ) : bernKL x x=0 := by unfold bernKL bitEntropy entropyTerm; ring
  simp [klDefect,he]

theorem klDefect_prime_at_s (s t : ℝ) : klDefect' s t s=0 := by
  have he (x : ℝ) : bernKL' x x=0 := by unfold bernKL' entropySlope; ring
  simp [klDefect',he]

end
end FranklV10MaskedKLDefect
#print axioms FranklV10MaskedKLDefect.klDefect_prime_derivative
#print axioms FranklV10MaskedKLDefect.klDefect_zero
