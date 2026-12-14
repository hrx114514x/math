import Suite.FranklV10MaskedRegularForecast
import Suite.FranklV10MaskedInfoTheorem
import Suite.FranklV10MaskedWorldGain

namespace FranklV10MaskedRegularCurve
open Finset Real FranklV10MaskedConstants FranklV10MaskedConcreteChain
open FranklV10MaskedInfoLocal FranklV10MaskedInfoTheorem FranklV10MaskedInfoCost
open FranklV10MaskedWorld FranklV10MaskedWorldMaskEntropy FranklV10MaskedWorldGain
open FranklV10MaskedRegularForecast FranklV10MaskedKLSum FranklV10MaskedKLCoeff
noncomputable section
variable {U V : Type*}

theorem regular_expected_deficit (X : Words U) (Y : Words V) (n : ℕ) (s t : ℝ)
    (hX : ∀ i : Fin n,siteRate X.support X.mass X.bit i=s)
    (hY : ∀ i : Fin n,siteRate Y.support Y.mass Y.bit i=t) :
    expectedDeficit X Y n≤s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n) := by
  have hh := gain_nonneg X Y n
  rw [gain_is_entropy_gap] at hh
  have hrate (i : Fin n) : (∑ u∈X.support.filter (fun u => X.bit u i=true),X.mass u)=s := hX i
  simp_rw [hrate,← mul_sum] at hh
  change 0≤(∑ u∈X.support,X.mass u*maskEntropy X Y n u)-
    s*(∑ k : Fin n,FranklV10MaskedStatement.fullEntropy Y k) at hh
  rw [← full_entropy_chain] at hh
  unfold expectedDeficit
  simp_rw [mul_sub,sum_sub_distrib]
  rw [expected_rate_cost]
  simp_rw [hX,hY,← mul_sum]
  have he : (∑ i : Fin n,bitEntropy t)=(n:ℝ)*bitEntropy t := by simp [nsmul_eq_mul]
  rw [he]
  linarith only [hh]

/-- Exact regular-product entropy-deficit contraction, independent of the
existence of maximizing laws. Applying it to maximizers in an
intersection-closed support gives the manuscript's non-strict (12). -/
theorem regular_product_deficit (X : Words U) (Y : Words V) (n : ℕ) {s t : ℝ}
    (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1)
    (hX : ∀ i : Fin n,siteRate X.support X.mass X.bit i=s)
    (hY : ∀ i : Fin n,siteRate Y.support Y.mass Y.bit i=t) :
    (n:ℝ)*bitEntropy (s*t)-outEntropy X Y n≤
      KLk s t*((n:ℝ)*bitEntropy s-prefixEntropy X.support X.mass X.bit n)+
       s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n) := by
  have hi := masked_information_theorem_three X Y n (fixedRead X n)
  have hd := regular_expected_deficit X Y n s t hX hY
  have hmap (k : ℕ) (hk : k∈range n) :
      bitEntropy (t*s)-localReadMain X Y (fixedRead X n) k ≤
        KLk s t*(bitEntropy s-(∑ a : History k,baseMass X k a*bitEntropy (forecast X k a))) := by
    let K : Fin n := ⟨k,mem_range.mp hk⟩
    have hkY : siteRate Y.support Y.mass Y.bit k=t := hY K
    have hkX : siteRate X.support X.mass X.bit k=s := hX K
    have htMean := (mean_forecast_eq_rate X k).trans hkX
    have hl := finite_forecast_kl_contraction (univ : Finset (History k)) (baseMass X k) (forecast X k)
      hs hs' ht ht' (fun a _ => baseMass_nonneg X k a) (baseMass_probability X k)
      (fun a _ => forecast_unit X k a) htMean
    unfold localReadMain
    change bitEntropy (t*s)-(∑ a : History k,baseMass X k a*bitEntropy
      (forecast X k a*siteRate Y.support Y.mass Y.bit k))≤_
    rw [hkY]
    simpa only [mul_comm t] using hl
  have hh := sum_le_sum (fun k hk => hmap k hk)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_range,← fixed_forecasts_chain] at hh
  rw [mul_comm s t]
  linarith only [hi,hd,hh]

end
end FranklV10MaskedRegularCurve
#print axioms FranklV10MaskedRegularCurve.regular_product_deficit
