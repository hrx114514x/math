import Suite.FranklV10MaskedRegularCurve
import Suite.FranklV10MaskedKLStrict

namespace FranklV10MaskedRegularStrict
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedConcreteChain
open FranklV10MaskedInfoLocal FranklV10MaskedInfoTheorem FranklV10MaskedInfoCost
open FranklV10MaskedWorld FranklV10MaskedRegularForecast FranklV10MaskedRegularCurve
open FranklV10MaskedKLSum FranklV10MaskedKLCoeff FranklV10MaskedKLStrict
noncomputable section
variable {U V : Type*}

theorem nonconstant_forecast_of_deficit (X : Words U) (n : ℕ) (s : ℝ)
    (hδ : 0<(n:ℝ)*bitEntropy s-prefixEntropy X.support X.mass X.bit n) :
    ∃ k∈range n,∃ a : History k,0<baseMass X k a ∧ forecast X k a≠s := by
  classical
  by_contra h
  push_neg at h
  have he (k : ℕ) (hk : k∈range n) :
      (∑ a : History k,baseMass X k a*bitEntropy (forecast X k a))=bitEntropy s := by
    have hh (a : History k) :
        baseMass X k a*bitEntropy (forecast X k a)=baseMass X k a*bitEntropy s := by
      rcases eq_or_lt_of_le (baseMass_nonneg X k a) with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      · rw [h k hk a hp]
    simp_rw [hh,← sum_mul,baseMass_probability,one_mul]
  have hb : prefixEntropy X.support X.mass X.bit n=(n:ℝ)*bitEntropy s := by
    rw [fixed_forecasts_chain X n,sum_congr rfl he,sum_const,nsmul_eq_mul,card_range]
  linarith only [hδ,hb]

/-- Strict regular-product deficit contraction whenever the first
input has positive entropy deficit. -/
theorem regular_product_deficit_strict (X : Words U) (Y : Words V) (n : ℕ) {s t : ℝ}
    (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1)
    (hX : ∀ i : Fin n,siteRate X.support X.mass X.bit i=s)
    (hY : ∀ i : Fin n,siteRate Y.support Y.mass Y.bit i=t)
    (hδ : 0<(n:ℝ)*bitEntropy s-prefixEntropy X.support X.mass X.bit n) :
    (n:ℝ)*bitEntropy (s*t)-outEntropy X Y n<
      KLk s t*((n:ℝ)*bitEntropy s-prefixEntropy X.support X.mass X.bit n)+
       s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n) := by
  have hi := masked_information_theorem_three X Y n (fixedRead X n)
  have hd := regular_expected_deficit X Y n s t hX hY
  let A := fun k => bitEntropy (t*s)-localReadMain X Y (fixedRead X n) k
  let B := fun k => KLk s t*(bitEntropy s-(∑ a : History k,baseMass X k a*bitEntropy (forecast X k a)))
  have side (k : ℕ) (hk : k∈range n) :
      (∑ a : History k,baseMass X k a*forecast X k a)=s := (mean_forecast_eq_rate X k).trans (hX ⟨k,mem_range.mp hk⟩)
  have main (k : ℕ) (hk : k∈range n) :
      localReadMain X Y (fixedRead X n) k=
        ∑ a : History k,baseMass X k a*bitEntropy (t*forecast X k a) := by
    have ht' : siteRate Y.support Y.mass Y.bit k=t := hY ⟨k,mem_range.mp hk⟩
    change (∑ a : History k,baseMass X k a*bitEntropy (forecast X k a*siteRate Y.support Y.mass Y.bit k))=_
    rw [ht']
    simp only [mul_comm t]
  have hnon (k : ℕ) (hk : k∈range n) : A k≤B k := by
    unfold A B
    rw [main k hk]
    exact finite_forecast_kl_contraction (univ : Finset (History k)) (baseMass X k) (forecast X k)
      hs hs' ht ht' (fun a _ => baseMass_nonneg X k a) (baseMass_probability X k)
      (fun a _ => forecast_unit X k a) (side k hk)
  obtain ⟨k,hk,a,hpa,ha⟩ := nonconstant_forecast_of_deficit X n s hδ
  have hstrict : A k<B k := by
    unfold A B
    rw [main k hk]
    exact finite_forecast_kl_contraction_strict (univ : Finset (History k)) (baseMass X k) (forecast X k)
      hs hs' ht ht' (fun a _ => baseMass_nonneg X k a) (baseMass_probability X k)
      (fun a _ => forecast_unit X k a) (side k hk) ⟨a,mem_univ a,hpa,ha⟩
  have hh := sum_lt_sum hnon ⟨k,hk,hstrict⟩
  unfold A B at hh
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_range,← fixed_forecasts_chain] at hh
  rw [mul_comm s t]
  linarith only [hi,hd,hh]

end
end FranklV10MaskedRegularStrict
#print axioms FranklV10MaskedRegularStrict.regular_product_deficit_strict
