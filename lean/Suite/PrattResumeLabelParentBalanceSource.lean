import Suite.PrattResumeLabelRenewalMeasureSource
import Suite.PrattResumeLabelParentBalance

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem pratt_label_parent_balance_profile (q : ℕ) (u : ℝ) :
    |prattLabelMass u q-prattLabelRenewalProfile (labelCost (prattLabelImmediateParentTest q)) u|
      ≤Real.exp (-u) := by
  let P := (Finset.Icc 1 ⌊Real.exp u⌋₊).filter Nat.Prime
  have E : (∑ p∈P,labelCost (prattLabelTest q) p)=
      ∑ p∈P,(prattLabelTest q p+labelCost (prattLabelImmediateParentTest q) p) :=
    Finset.sum_congr rfl (fun p hp=>pratt_label_actual_parent_balance q p (Finset.mem_filter.mp hp).2)
  change |Real.exp (-u)*(∑ p∈P,labelCost (prattLabelTest q) p)-
    Real.exp (-u)*(∑ p∈P,labelCost (prattLabelImmediateParentTest q) p)|≤_
  rw [E,Finset.sum_add_distrib,mul_add,add_sub_cancel_right,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans_eq (mul_one _)
  unfold prattLabelTest
  rw [←Finset.sum_filter]
  by_cases H : q∈P
  · have HE : P.filter (fun p=>p=q)={q} := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨And.right,fun hp=>⟨hp.symm ▸ H,hp⟩⟩
    rw [HE]
    norm_num
  · have HE : P.filter (fun p=>p=q)=∅ := by
      ext p
      simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false,not_and]
      exact fun hP hEq=>H (hEq ▸ hP)
    rw [HE]
    norm_num

/-- The actual limiting distribution satisfies the exact nonnegative
balance equality. Strict positivity is not asserted here. -/
theorem pratt_labels_parent_balance_source (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∃ c : ℕ→ℝ,
      (∀ q,0≤c q) ∧ (∀ q,¬q.Prime→c q=0) ∧ Summable c ∧
      (∀ u : ℝ,4≤u→ Summable (fun q=>|prattLabelMass u q-c q|) ∧
        (∑' q,|prattLabelMass u q-c q|)≤K*u^(-a)) ∧
      (∀ q, c q=(∑' r, if q∈children r then c r else 0)) := by
  obtain ⟨K,hK,c,hC,hP,hCs,hL1,hRep⟩:=pratt_labels_renewal_measure_source H a ha ha'
  refine ⟨K,hK,c,hC,hP,hCs,hL1,?_⟩
  intro q
  have HT (g : ℕ→ℝ) (hg : ∀ r,r.Prime→|g r|≤1) :
      Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 (∑' r,g r*c r)) := by
    have HS : Tendsto (fun u : ℝ=>K*u^(-a)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul K
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) _ HS
    filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
    rw [Real.norm_eq_abs]
    exact (hRep g hg).2 u hu
  have hTest : (∑' r,prattLabelTest q r*c r)=c q := by
    rw [tsum_eq_single q]
    · simp [prattLabelTest]
    · intro r hr
      simp [prattLabelTest,hr]
  have HTq := HT (prattLabelTest q) (fun r _=>pratt_label_test_normalized q r)
  rw [hTest] at HTq
  let B := ∑' r,if q∈children r then c r else 0
  have HTP := HT (prattLabelImmediateParentTest q) (fun r _=>pratt_label_parent_test_normalized q r)
  have HP : (∑' r,prattLabelImmediateParentTest q r*c r)=B :=
    tsum_congr (fun r=>by unfold prattLabelImmediateParentTest; split <;> simp_all)
  rw [HP] at HTP
  have Hsub : Tendsto (fun u : ℝ=>prattLabelMass u q-
    prattLabelRenewalProfile (labelCost (prattLabelImmediateParentTest q)) u)
      atTop (𝓝 (c q-B)) := HTq.sub HTP
  have Hzero : Tendsto (fun u : ℝ=>|prattLabelMass u q-
    prattLabelRenewalProfile (labelCost (prattLabelImmediateParentTest q)) u|) atTop (𝓝 0) :=
    squeeze_zero (fun _=>abs_nonneg _) (pratt_label_parent_balance_profile q)
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have H : |c q-B|=0 := tendsto_nhds_unique Hsub.abs Hzero
  exact sub_eq_zero.mp (abs_eq_zero.mp H)

#print axioms pratt_labels_parent_balance_source
end
end Pratt
