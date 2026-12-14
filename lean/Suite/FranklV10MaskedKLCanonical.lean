import Suite.FranklV10MaskedKLContraction

namespace FranklV10MaskedKLCanonical
open Set Real FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedKLCoeff FranklV10MaskedKLDefect
open FranklV10MaskedKLContraction
noncomputable section

def canonicalKL (u s : ℝ) := u*log (u/s)+(1-u)*log ((1-u)/(1-s))

theorem bernKL_eq_standard {s u : ℝ} (hs : 0<s) (hs' : s<1) :
    bernKL s u=canonicalKL u s := by
  have hterm (x a : ℝ) (ha : a≠0) : x*log (x/a)=x*log x-x*log a := by
    by_cases hx : x=0
    · simp [hx]
    · rw [log_div hx ha,mul_sub]
  unfold canonicalKL bernKL bitEntropy entropyTerm
  rw [hterm u s hs.ne',hterm (1-u) (1-s) (sub_pos.mpr hs').ne']
  ring

theorem bernoulli_kl_actual_contraction {s t : ℝ} (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1) :
    (∀ u∈Icc (0:ℝ) 1,canonicalKL (t*u) (t*s)≤KLk s t*canonicalKL u s) ∧
      (∀ u∈Ioc s (1:ℝ),canonicalKL (t*u) (t*s)<KLk s t*canonicalKL u s) := by
  have hts := mul_pos ht hs
  have hts' : t*s<1 := (mul_le_of_le_one_left hs.le ht'.le).trans_lt hs'
  simpa only [bernKL_eq_standard hs hs',bernKL_eq_standard hts hts'] using kl_contraction hs hs' ht ht'

end
end FranklV10MaskedKLCanonical
#print axioms FranklV10MaskedKLCanonical.bernoulli_kl_actual_contraction
