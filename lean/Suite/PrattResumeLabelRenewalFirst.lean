import Suite.PrattResumeLabelRenewalPrimitive
import Suite.PrattV14LabelCost
import Suite.PrattResumeLabelFirstReal

namespace Pratt
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelRenewalCorrection (f : ℕ→ℝ) (u : ℝ) : ℝ :=
  ∑ p∈(Finset.Icc 1 ⌊Real.exp u⌋₊).filter Nat.Prime,f p/((p:ℝ)*((p:ℝ)-1))

theorem pratt_label_renewal_partial_source (f : ℕ→ℝ) (u : ℝ) (hu : 0≤u) :
    prattLabelPrimeChildModel ⌊Real.exp u⌋₊ f=
      prattLabelRenewalProfile f u+
      (∫ t in (0:ℝ)..u,prattLabelRenewalProfile f t)+prattLabelRenewalCorrection f u := by
  rw [pratt_label_renewal_primitive f u hu]
  unfold prattLabelPrimeChildModel prattLabelRenewalCorrection
  rw [add_sub_cancel,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpP := (Finset.mem_filter.mp hp).2
  have HP : (2:ℝ)≤p := by exact_mod_cast hpP.two_le
  field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
  <;> ring

theorem pratt_label_first_prefix_label_cost (g : ℕ→ℝ) (N : ℕ) :
    (∑ p∈(Finset.Icc 1 N).filter Nat.Prime,labelCost g p)=
      (∑ p∈(Finset.Icc 1 N).filter Nat.Prime,g p)+prattLabelFirstPrefix N (labelCost g) := by
  unfold prattLabelFirstPrefix
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpP := (Finset.mem_filter.mp hp).2
  have h₂ := hpP.two_le
  have hN : 0<p-1 := by omega
  have hS : (p-1).divisors.filter Nat.Prime=children p := by
    ext q
    simp only [children,Finset.mem_filter,Nat.mem_divisors,Nat.mem_primeFactors,hN.ne',and_true,and_comm]
  rw [hS]
  by_cases h : p≤2
  · obtain rfl : p=2 := by omega
    rw [labelCost,if_pos (by decide)]
    have hEmpty : children 2=∅ := by
      norm_num [children]
    rw [hEmpty,Finset.sum_empty,add_zero]
  · exact labelCost_step g (lt_of_not_ge h)

theorem pratt_label_actual_renewal_first (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ u : ℝ,4≤u → ∀ g : ℕ→ℝ,
      (∀ q,q.Prime→|g q|≤1) →
      |prattLabelRenewalProfile (labelCost g) u-prattLabelRenewalProfile g u-
        prattLabelPrimeChildModel ⌊Real.exp u⌋₊ (labelCost g)/u|≤K*u^(-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_first_moment_source H a ha ha'
  let B := 2/Real.log 2
  have hB : 0<B := div_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨B*K,by positivity,?_⟩
  intro u hu g hg
  let T := labelCost g
  let x := Real.exp u
  let N := ⌊x⌋₊
  let f (p : ℕ) := T p/B
  have hF (p : ℕ) (hp : p.Prime) : |f p|≤Real.log (p:ℝ) := by
    unfold f
    rw [abs_div,abs_of_pos hB]
    exact (div_le_iff₀ hB).mpr ((labelCost_abs_log_bound g p hp hg).trans_eq (by unfold B; ring))
  have hX : 1≤x := Real.one_le_exp_iff.mpr (by linarith)
  have hLg : 4≤Real.log x := by rw [Real.log_exp]; assumption
  have HU := HK x hX hLg f hF
  change |prattLabelFirstPrefix N f-(x/Real.log x)*prattLabelPrimeChildModel N f|≤K*x*(Real.log x)^(-a) at HU
  have hEG : B*(prattLabelFirstPrefix N f)=prattLabelFirstPrefix N T := by
    unfold prattLabelFirstPrefix
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _=>by unfold f; field_simp [hB.ne'])
  have hEM : B*(prattLabelPrimeChildModel N f)=prattLabelPrimeChildModel N T := by
    unfold prattLabelPrimeChildModel
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _=>by
      unfold f
      rw [←mul_div_assoc,show B*(T q/B)=T q by field_simp [hB.ne'] ])
  have HA : prattLabelRenewalProfile T u-prattLabelRenewalProfile g u =
      Real.exp (-u)*prattLabelFirstPrefix N T := by
    unfold prattLabelRenewalProfile prattLabelExpPrimeSum
    rw [pratt_label_first_prefix_label_cost g N]
    ring
  have HE : Real.exp (-u)*x=1 := by unfold x; rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have Hlog : Real.log x=u := Real.log_exp u
  rw [Hlog] at HU
  have E : Real.exp (-u)*(B*prattLabelFirstPrefix N f)-
      (B*prattLabelPrimeChildModel N f)/u=
      (Real.exp (-u)*B)*(prattLabelFirstPrefix N f-
        (x/u)*prattLabelPrimeChildModel N f) := by
    have HA' : Real.exp (-u)*B*x=B := by
      rw [show Real.exp (-u)*B*x=(Real.exp (-u)*x)*B by ring,HE,one_mul]
    rw [mul_sub]
    have HX' : Real.exp (-u)*B*(x/u*prattLabelPrimeChildModel N f)=
        (Real.exp (-u)*B*x)*prattLabelPrimeChildModel N f/u := by ring
    rw [HX',HA']
    ring
  change |prattLabelRenewalProfile T u-prattLabelRenewalProfile g u-
    prattLabelPrimeChildModel N T/u|≤B*K*u^(-a)
  have E : Real.exp (-u)*(B*prattLabelFirstPrefix N f)-
      (B*prattLabelPrimeChildModel N f)/u=
      (Real.exp (-u)*B)*(prattLabelFirstPrefix N f-
        (x/u)*prattLabelPrimeChildModel N f) := by
    have HA' : Real.exp (-u)*B*x=B := by
      rw [show Real.exp (-u)*B*x=(Real.exp (-u)*x)*B by ring,HE,one_mul]
    rw [mul_sub]
    have HX' : Real.exp (-u)*B*(x/u*prattLabelPrimeChildModel N f)=
        (Real.exp (-u)*B*x)*prattLabelPrimeChildModel N f/u := by ring
    rw [HX',HA']
    ring
  change |prattLabelRenewalProfile T u-prattLabelRenewalProfile g u-
    prattLabelPrimeChildModel N T/u|≤B*K*u^(-a)
  rw [HA,←hEG,←hEM,E]
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤Real.exp (-u)*B)]
  exact (mul_le_mul_of_nonneg_left HU (by positivity)).trans_eq
    (by rw [show Real.exp (-u)*B*(K*x*u^(-a))=
      (Real.exp (-u)*x)*((B*K)*u^(-a)) by ring,HE,one_mul])

#print axioms pratt_label_renewal_partial_source
#print axioms pratt_label_actual_renewal_first
end
end Pratt
