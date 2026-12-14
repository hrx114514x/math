import Suite.FranklV22YZExteriorPrices
namespace FranklV22YZExteriorPrices
open Finset Set
open scoped BigOperators
theorem normalized_to_original_second_tier {I : Type*} [Fintype I]
    (v : I→ℝ) (w : I→ℝ) (score : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hV : ∀ i,(0.000000452169:ℝ)<v i)
    (hPayment : (∑ i,w i*v i)≤score/(BE:ℝ)) :
    (0.0000040593:ℝ)<score := by
  have hBE : (0:ℝ)<(BE:ℝ) := by norm_num [BE,sigma,gamma,a]
  obtain ⟨i,hi⟩ : ∃ i,0<w i := by
    by_contra! H
    have V : (∑ i,w i)≤0 := sum_nonpos (fun i _=>H i)
    linarith only [hW,V]
  have E : (0.000000452169:ℝ)<∑ i,w i*v i := by
    calc
      _ = ∑ i,w i*0.000000452169 := by rw [←sum_mul,hW,one_mul]
      _ < _ := sum_lt_sum (fun i _=>mul_le_mul_of_nonneg_left (hV i).le (hw i))
        ⟨i,mem_univ i,mul_lt_mul_of_pos_left (hV i) hi⟩
  have A : ((0.0000040593:ℚ):ℝ)<((BE*0.000000452169:ℚ):ℝ) :=
    Rat.cast_lt.mpr directed_payment_constants.2.1
  push_cast at A
  nlinarith only [A,(lt_div_iff₀ hBE).mp (E.trans_le hPayment)]
#print axioms normalized_to_original_second_tier
end FranklV22YZExteriorPrices
