import Suite.FranklV10MaskedKLContraction

namespace FranklV10MaskedKLSum
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedKLCoeff
open FranklV10MaskedKLDefect FranklV10MaskedKLContraction
noncomputable section
variable {I : Type*}

/-- The exact relative-entropy mean identity used when summing the
scalar contraction over a forecast law of fixed mean. -/
theorem mean_kl_entropy_gap (S : Finset I) (p u : I→ℝ) {s : ℝ}
    (hp : ∑ i∈S,p i=1) (hu : ∑ i∈S,p i*u i=s) :
    (∑ i∈S,p i*bernKL s (u i))=bitEntropy s-(∑ i∈S,p i*bitEntropy (u i)) := by
  have he (i : I) : p i*bernKL s (u i)=-(p i*bitEntropy (u i))
      -(p i*u i)*log s-(p i-p i*u i)*log (1-s) := by unfold bernKL; ring
  simp_rw [he,sum_sub_distrib,sum_neg_distrib,← sum_mul]
  rw [sum_sub_distrib,hp,hu]
  unfold bitEntropy FranklV10Coupling.entropyTerm
  ring

/-- Exact weighted Jensen-deficit contraction for arbitrary finite
forecast laws with mean s. -/
theorem finite_forecast_kl_contraction (S : Finset I) (p u : I→ℝ) {s t : ℝ}
    (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1)
    (hp₀ : ∀ i∈S,0≤p i) (hp : ∑ i∈S,p i=1)
    (hu₀ : ∀ i∈S,u i∈Icc (0:ℝ) 1) (hu : ∑ i∈S,p i*u i=s) :
    bitEntropy (t*s)-(∑ i∈S,p i*bitEntropy (t*u i)) ≤
      KLk s t*(bitEntropy s-(∑ i∈S,p i*bitEntropy (u i))) := by
  have hsc := (kl_contraction hs hs' ht ht').1
  have hmean : (∑ i∈S,p i*(t*u i))=t*s := by
    have he (i : I) : p i*(t*u i)=t*(p i*u i) := by ring
    simp_rw [he,← mul_sum,hu]
  have hh := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hsc (u i) (hu₀ i hi)) (hp₀ i hi))
  have he (i : I) : p i*(KLk s t*bernKL s (u i))=KLk s t*(p i*bernKL s (u i)) := by ring
  simp_rw [he,← mul_sum,mean_kl_entropy_gap _ _ _ hp hu,mean_kl_entropy_gap _ _ _ hp hmean] at hh
  exact hh

end
end FranklV10MaskedKLSum
#print axioms FranklV10MaskedKLSum.finite_forecast_kl_contraction
