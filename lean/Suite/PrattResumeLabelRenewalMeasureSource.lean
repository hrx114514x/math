import Suite.PrattResumeLabelRenewalMassL1
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

/-- The summable positive limiting coordinate mass represents the
actual normalized Pratt label statistic for every signed test g. -/
theorem pratt_labels_renewal_measure_source (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∃ c : ℕ→ℝ,
      (∀ q,0≤c q) ∧ (∀ q,¬q.Prime→c q=0) ∧ Summable c ∧
      (∀ u : ℝ,4≤u→ Summable (fun q=>|prattLabelMass u q-c q|) ∧
        (∑' q,|prattLabelMass u q-c q|)≤K*u^(-a)) ∧
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
        Summable (fun q=>g q*c q) ∧ ∀ u : ℝ,4≤u →
        |prattLabelRenewalProfile (labelCost g) u-(∑' q,g q*c q)|≤K*u^(-a) := by
  obtain ⟨K,hK,c,hC,hP,hCs,hL1⟩:=pratt_labels_renewal_mass_l1 H a ha ha'
  refine ⟨K,hK,c,hC,hP,hCs,hL1,?_⟩
  intro g hg
  have hCdom (q : ℕ) : |g q*c q|≤c q := by
    rw [abs_mul,abs_of_nonneg (hC q)]
    by_cases hp : q.Prime
    · exact mul_le_of_le_one_left (hC q) (hg q hp)
    · rw [hP q hp,mul_zero]
  have hCg : Summable (fun q=>g q*c q) :=
    (Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hCdom hCs).of_abs
  refine ⟨hCg,?_⟩
  intro u hu
  let P := prattLabelExpPrimeCut u
  let d (q : ℕ) := prattLabelMass u q-c q
  have hF (q : ℕ) (hq : q∉P) : g q*prattLabelMass u q=0 := by
    rw [pratt_label_mass_support u q hq,mul_zero]
  have hT : (∑' q,g q*prattLabelMass u q)=prattLabelRenewalProfile (labelCost g) u := by
    rw [pratt_label_profile_finite_mass]
    exact tsum_eq_sum hF
  have hS : Summable (fun q=>g q*prattLabelMass u q) := summable_of_ne_finset_zero hF
  have hDom (q : ℕ) : |g q*d q|≤|d q| := by
    rw [abs_mul]
    by_cases hp : q.Prime
    · exact mul_le_of_le_one_left (abs_nonneg _) (hg q hp)
    · have HQ : q∉P := fun hh=>hp (Finset.mem_filter.mp hh).2
      simp [d,hP q hp,pratt_label_mass_support u q HQ]
  have hAbs : Summable (fun q=>|g q*d q|) :=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hDom (hL1 u hu).1
  rw [←hT,←hS.tsum_sub hCg]
  have H : (∑' q,(g q*prattLabelMass u q-g q*c q))=(∑' q,g q*d q) :=
    tsum_congr (fun q=>by unfold d; ring)
  rw [H]
  have HA : |∑' q,g q*d q|≤∑' q,|g q*d q| := by
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm
      (f:=fun q=>g q*d q) (by simpa only [Real.norm_eq_abs] using hAbs))
  exact HA.trans ((hAbs.tsum_le_tsum hDom (hL1 u hu).1).trans (hL1 u hu).2)

#print axioms pratt_labels_renewal_measure_source
end
end Pratt
