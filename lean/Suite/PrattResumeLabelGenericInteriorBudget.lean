import Suite.PrattResumeLabelGenericInteriorError
import Suite.PrattResumeLabelGenericSquareBase
import Suite.PrattResumeLabelCenteredCancel
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_generic_outer_abs (X : ℕ) (hX : 0<X) (hU : 4≤Real.log (X:ℝ))
    (Y : ℕ→ℝ) (B : ℝ) (hB : 0≤B) (hY : ∀ q,q.Prime→|Y q|≤B*Real.log (q:ℝ)) :
    (∑ q∈prattLabelInteriorBasePrimes X,|Y q|/((q:ℝ)-1))≤
      B*(2+prattLabelCenteredCancelConstant)*Real.log (X:ℝ) := by
  let U := Real.log (X:ℝ)
  let v := Real.log (2*(X:ℝ))
  let P := prattLabelInteriorBasePrimes X
  have hX₀ : 0<(X:ℝ) := by exact_mod_cast hX
  change (∑ q∈P,|Y q|/((q:ℝ)-1))≤B*(2+prattLabelCenteredCancelConstant)*U
  let C := prattLabelCenteredCancelConstant
  have hC : 0≤C := by
    unfold C prattLabelCenteredCancelConstant
    exact add_nonneg pratt_label_mertens_error_nonneg
      (mul_nonneg (by norm_num) (tsum_nonneg (fun _=>by positivity)))
  have hV : U≤v ∧ v≤2*U := by
    change 4≤U at hU
    change U≤Real.log (2*(X:ℝ)) ∧ Real.log (2*(X:ℝ))≤2*U
    rw [Real.log_mul (by norm_num) hX₀.ne']
    change U≤Real.log (2:ℝ)+U ∧ Real.log (2:ℝ)+U≤2*U
    constructor
    · linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
    · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hModel : (∑ q∈P,Real.log (q:ℝ)/((q:ℝ)-1))≤(2+C)*U := by
    have HH := pratt_label_log_totient_model v (by change 4≤U at hU; linarith [hV.1])
    have hQ := pratt_label_interior_base_is_prefix X hX
    change P=prattLabelExpPrimeCut v at hQ
    have hR := (le_abs_self _).trans HH
    unfold prattLabelPrimeChildModel at hR
    change (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))-v≤C at hR
    rw [←hQ] at hR
    nlinarith only [hR,hV.2,mul_nonneg hC (show 0≤U-1 by change 4≤U at hU; linarith)]
  have hSum : (∑ q∈P,|Y q|/((q:ℝ)-1))≤B*((2+C)*U) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hModel hB)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    rw [←mul_div_assoc]
    have hp := (Finset.mem_filter.mp hq).2
    have h₂ : (2:ℝ)≤q := by exact_mod_cast hp.two_le
    exact div_le_div_of_nonneg_right (hY q hp) (by linarith)

  exact hSum.trans_eq (by unfold C; ring)

theorem pratt_label_generic_interior_error_short (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ (X : ℕ),0<X→let U := Real.log (X:ℝ)
      4≤U → ∀ Y : ℕ→ℝ,(∀ q,q.Prime→|Y q|≤B*Real.log (q:ℝ)) →
        let W := prattLabelInteriorSquareWeight X Y
        (∑ d∈prattLabelSourceCutoff X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))≤
          K*U*(1+Real.log U) := by
  let D := 4*B^2*Real.log 2
  let C := prattLabelCenteredCancelConstant
  let H := 3+2*prattLabelMertensError
  have hD : 0<D := by unfold D; positivity
  have hH : 0<H := by unfold H; linarith [pratt_label_mertens_error_nonneg]
  have hC : 0≤C := by
    unfold C prattLabelCenteredCancelConstant
    exact add_nonneg pratt_label_mertens_error_nonneg
      (mul_nonneg (by norm_num) (tsum_nonneg (fun _=>by positivity)))
  refine ⟨2*Real.exp 1*D+B^2*H*(2+C),by positivity,?_⟩
  intro X hX U hU Y hY
  let P := prattLabelInteriorBasePrimes X
  have hU₀ : 0<U := by linarith
  have hL : 0≤1+Real.log U := by linarith [Real.log_nonneg (show 1≤U by linarith)]
  have hSq (t : ℝ) (ht : 0≤t) : prattLabelRenewalProfile (fun q=>Y q^2) t≤D*(1+t)^(1-(0:ℝ)) := by
    rw [sub_zero,Real.rpow_one]
    exact pratt_label_generic_square_base Y B hB hY t ht
  refine (pratt_label_generic_interior_error X Y B D 0 hB.le hY hU hD.le (by norm_num) hSq).trans ?_
  rw [sub_zero,Real.rpow_one]
  have hR : (∑ q∈P,|Y q|/(q:ℝ))≤B*(2+C)*U := by
    refine le_trans ?_ (pratt_label_generic_outer_abs X hX hU Y B hB.le hY)
    apply Finset.sum_le_sum
    intro q hq
    have hqp := (Finset.mem_filter.mp hq).2
    have hqQ : (2:ℝ)≤q := by exact_mod_cast hqp.two_le
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) (by linarith)
  have ha : 1+U≤2*U := by linarith
  change Real.exp 1*D*(1+U)*(1+Real.log U)+B*H*(1+Real.log U)*(∑ q∈P,|Y q|/(q:ℝ))≤_
  calc
    _ ≤ Real.exp 1*D*(2*U)*(1+Real.log U)+B*H*(1+Real.log U)*(B*(2+C)*U) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) hL)
        (mul_le_mul_of_nonneg_left hR (by positivity))
    _ = _ := by ring

#print axioms pratt_label_generic_interior_error_short
end
end Pratt
