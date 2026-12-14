import Suite.PrattResumeLabelRenewalMeanSource
import Suite.PrattResumeLabelCentered
import Suite.PrattResumeLabelMertensProfile

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

def prattLabelCenteredCancelConstant : ℝ :=
  prattLabelMertensError+4*(∑' q : ℕ,1/(q:ℝ)^(3/2:ℝ))

theorem pratt_label_log_totient_model (u : ℝ) (hu : 1≤u) :
    |prattLabelPrimeChildModel ⌊Real.exp u⌋₊ (fun q=>Real.log (q:ℝ))-u|≤
      prattLabelCenteredCancelConstant := by
  let P := (Finset.Icc 1 ⌊Real.exp u⌋₊).filter Nat.Prime
  let C := ∑ q∈P,Real.log (q:ℝ)/((q:ℝ)*((q:ℝ)-1))
  have HE : prattLabelPrimeChildModel ⌊Real.exp u⌋₊ (fun q=>Real.log (q:ℝ))=
      prattLabelPrimeLogRealPrefix u+C := by
    unfold prattLabelPrimeChildModel prattLabelPrimeLogRealPrefix prattLabelPrimeLogPrefix C
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hqP := (Finset.mem_filter.mp hq).2
    have h₂ : (2:ℝ)≤q := by exact_mod_cast hqP.two_le
    field_simp [show (q:ℝ)≠0 by linarith,show (q:ℝ)-1≠0 by linarith] <;> ring
  let w (q : ℕ) := 1/(q:ℝ)^(3/2:ℝ)
  have hw : Summable w := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h₀ (q : ℕ) : 0≤w q := by unfold w; positivity
  have hP₀ (q : ℕ) (hq : q∈P) : 0≤Real.log (q:ℝ)/((q:ℝ)*((q:ℝ)-1)) := by
    have h₂ : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (by linarith))
  have hB (q : ℕ) (hq : q∈P) : Real.log (q:ℝ)/((q:ℝ)*((q:ℝ)-1))≤4*w q := by
    have h₂ : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    have hQ : (0:ℝ)<q := by linarith
    have hL : Real.log (q:ℝ)≤2*(q:ℝ)^(1/2:ℝ) := by
      have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQ (1/2:ℝ))
      rw [Real.log_rpow hQ] at H
      linarith
    have hD : (0:ℝ)<(q:ℝ)*((q:ℝ)-1) := mul_pos hQ (by linarith)
    have hD' : (q:ℝ)*((q:ℝ)/2)≤(q:ℝ)*((q:ℝ)-1) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ.le
    calc
      _ ≤ (2*(q:ℝ)^(1/2:ℝ))/((q:ℝ)*((q:ℝ)-1)) := div_le_div_of_nonneg_right hL hD.le
      _ ≤ (2*(q:ℝ)^(1/2:ℝ))/((q:ℝ)*((q:ℝ)/2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD'
      _ = 4*((q:ℝ)^(1/2:ℝ)/(q:ℝ)^2) := by ring
      _ = _ := by
        unfold w
        rw [←Real.rpow_natCast (q:ℝ) 2,←Real.rpow_sub hQ]
        norm_num only [Nat.cast_ofNat]
        rw [Real.rpow_neg hQ.le,one_div]
  have hC : |C|≤4*∑' q,w q := by
    rw [abs_of_nonneg (Finset.sum_nonneg hP₀)]
    refine (Finset.sum_le_sum hB).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hw.sum_le_tsum P (fun q _=>h₀ q)) (by norm_num)
  rw [HE,show prattLabelPrimeLogRealPrefix u+C-u=(prattLabelPrimeLogRealPrefix u-u)+C by ring]
  exact (abs_add_le _ _).trans (add_le_add (pratt_label_mertens_real_profile u hu) hC)

theorem pratt_labels_centered_cancellation_source (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      ∃ c : ℝ,|c|≤8 ∧
        Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) ∧
        ∀ u : ℝ,4≤u →
          |prattLabelPrimeChildModel ⌊Real.exp u⌋₊ (prattLabelCentered g c)|≤K*u^(1-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_renewal_mean_source H a ha ha'
  let B := prattLabelCenteredCancelConstant
  have hB : 0≤B := by
    unfold B prattLabelCenteredCancelConstant
    have H := pratt_label_mertens_error_nonneg
    have H' : 0≤∑' q : ℕ,1/(q:ℝ)^(3/2:ℝ) := tsum_nonneg (fun _=>by positivity)
    linarith
  refine ⟨K+8*B,by linarith,?_⟩
  intro g hg
  obtain ⟨c,hc⟩:=HK g hg
  have hT : Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have H : Tendsto (fun u : ℝ=>K*u^(-a)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul K
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) _ H
    filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
    rw [Real.norm_eq_abs]
    exact (hc u hu).1
  have hC : |c|≤8 := by
    apply le_of_tendsto hT.abs
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact pratt_label_renewal_profile_bound g hg u hu
  refine ⟨c,hC,hT,?_⟩
  intro u hu
  let N := ⌊Real.exp u⌋₊
  let P := prattLabelPrimeChildModel N (labelCost g)
  let Q := prattLabelPrimeChildModel N (fun q=>Real.log (q:ℝ))
  have HE : prattLabelPrimeChildModel N (prattLabelCentered g c)=
      (P-u*c)-c*(Q-u) := by
    have H : prattLabelPrimeChildModel N (prattLabelCentered g c)=P-c*Q := by
      unfold P Q prattLabelPrimeChildModel
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      unfold prattLabelCentered
      ring
    rw [H]
    ring
  rw [HE]
  have hQ : |Q-u|≤B := pratt_label_log_totient_model u (by linarith)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (hc u hu).2 (mul_le_mul hC hQ (abs_nonneg _) (by norm_num))).trans ?_
  have hU : 1≤u^(1-a) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤u) (by linarith : 0≤1-a)
  exact (add_le_add_left (le_mul_of_one_le_right (by positivity : 0≤8*B) hU) _).trans_eq (by ring)

#print axioms pratt_label_log_totient_model
#print axioms pratt_labels_centered_cancellation_source
end
end Pratt
