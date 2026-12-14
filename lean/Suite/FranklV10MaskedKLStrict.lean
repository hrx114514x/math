import Suite.FranklV10MaskedKLSum

namespace FranklV10MaskedKLStrict
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedKLCoeff
open FranklV10MaskedKLDefect FranklV10MaskedKLContraction FranklV10MaskedKLSum
noncomputable section
variable {I : Type*}

theorem exceeds_mean_of_nonconstant (S : Finset I) (p u : I→ℝ) {s : ℝ}
    (hp₀ : ∀ i∈S,0≤p i) (hp : ∑ i∈S,p i=1)
    (hu : ∑ i∈S,p i*u i=s) (hnc : ∃ i∈S,0<p i ∧ u i≠s) :
    ∃ i∈S,0<p i ∧ s<u i := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨k,hk,hpK,huK⟩ := hnc
  have hle (i : I) (hi : i∈S) : 0≤p i*(s-u i) := by
    rcases eq_or_lt_of_le (hp₀ i hi) with h₀|h₀
    · rw [← h₀,zero_mul]
    · exact mul_nonneg h₀.le (sub_nonneg.mpr (h i hi h₀))
  have hlt : 0<p k*(s-u k) :=
    mul_pos hpK (sub_pos.mpr (lt_of_le_of_ne (h k hk hpK) huK))
  have hsum := hlt.trans_le (single_le_sum hle hk)
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,hp,hu,one_mul,sub_self] at hsum
  exact (lt_irrefl _) hsum

theorem finite_forecast_kl_contraction_strict (S : Finset I) (p u : I→ℝ) {s t : ℝ}
    (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1)
    (hp₀ : ∀ i∈S,0≤p i) (hp : ∑ i∈S,p i=1)
    (hu₀ : ∀ i∈S,u i∈Icc (0:ℝ) 1) (hu : ∑ i∈S,p i*u i=s)
    (hnc : ∃ i∈S,0<p i ∧ u i≠s) :
    bitEntropy (t*s)-(∑ i∈S,p i*bitEntropy (t*u i)) <
      KLk s t*(bitEntropy s-(∑ i∈S,p i*bitEntropy (u i))) := by
  obtain ⟨hsc,hstrict⟩ := kl_contraction hs hs' ht ht'
  obtain ⟨k,hk,hpk,hsk⟩ := exceeds_mean_of_nonconstant S p u hp₀ hp hu hnc
  have hmean : (∑ i∈S,p i*(t*u i))=t*s := by
    have he (i : I) : p i*(t*u i)=t*(p i*u i) := by ring
    simp_rw [he,← mul_sum,hu]
  have hh := sum_lt_sum
    (fun i hi => mul_le_mul_of_nonneg_left (hsc (u i) (hu₀ i hi)) (hp₀ i hi))
    ⟨k,hk,mul_lt_mul_of_pos_left (hstrict (u k) ⟨hsk,(hu₀ k hk).2⟩) hpk⟩
  have he (i : I) : p i*(KLk s t*bernKL s (u i))=KLk s t*(p i*bernKL s (u i)) := by ring
  simp_rw [he,← mul_sum,mean_kl_entropy_gap _ _ _ hp hu,mean_kl_entropy_gap _ _ _ hp hmean] at hh
  exact hh

end
end FranklV10MaskedKLStrict
#print axioms FranklV10MaskedKLStrict.finite_forecast_kl_contraction_strict
