import Suite.FranklV10MaskedKLSum

namespace FranklV10MaskedKLCurve
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedKLCoeff FranklV10MaskedKLSum
noncomputable section
variable {I J : Type*}

/-- Exact algebraic passage from the one-copy information lower bound
to the multiplicative entropy-deficit curve. The information-chain
bound and existence of maximum-entropy laws remain separate premises. -/
theorem curve_from_information
    (T : Finset J) (S : J→Finset I) (p u : J→I→ℝ) {s t Hx Hy Hst Hout : ℝ}
    (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1)
    (hp₀ : ∀ j∈T,∀ i∈S j,0≤p j i) (hp : ∀ j∈T,(∑ i∈S j,p j i)=1)
    (hu₀ : ∀ j∈T,∀ i∈S j,u j i∈Icc (0:ℝ) 1)
    (hu : ∀ j∈T,(∑ i∈S j,p j i*u j i)=s)
    (hchain : Hx=∑ j∈T,∑ i∈S j,p j i*bitEntropy (u j i))
    (hinfo : (∑ j∈T,∑ i∈S j,p j i*bitEntropy (t*u j i)) -
      s*((T.card:ℝ)*bitEntropy t-Hy) ≤ Hout) (hfeasible : Hout≤Hst) :
    (T.card:ℝ)*bitEntropy (s*t)-Hst ≤
      KLk s t*((T.card:ℝ)*bitEntropy s-Hx)+s*((T.card:ℝ)*bitEntropy t-Hy) := by
  have hsum := sum_le_sum (fun j hj => finite_forecast_kl_contraction (S j) (p j) (u j)
    hs hs' ht ht' (hp₀ j hj) (hp j hj) (hu₀ j hj) (hu j hj))
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← hchain] at hsum
  rw [mul_comm s t]
  linarith only [hsum,hinfo,hfeasible]

end
end FranklV10MaskedKLCurve
#print axioms FranklV10MaskedKLCurve.curve_from_information
