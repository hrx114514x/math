import Suite.PrattResumeLabelFirstReal
import Suite.PrattResumeLabelRenewalBounds
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_labels_log_statistic_first (H : PrattLabelsExternalH) (a B : ℝ)
    (ha : 0<a) (ha' : a<1/2) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ u : ℝ,4≤u → ∀ f : ℕ→ℝ,
      (∀ q,q.Prime→|f q|≤B*Real.log (q:ℝ)) →
      |Real.exp (-u)*prattLabelFirstPrefix ⌊Real.exp u⌋₊ f-
        prattLabelPrimeChildModel ⌊Real.exp u⌋₊ f/u|≤K*u^(-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_first_moment_source H a ha ha'
  refine ⟨B*K,by positivity,?_⟩
  intro u hu f hf
  let x := Real.exp u
  let N := ⌊x⌋₊
  let F (q : ℕ) := f q/B
  have hF (q : ℕ) (hq : q.Prime) : |F q|≤Real.log (q:ℝ) := by
    unfold F
    rw [abs_div,abs_of_nonneg hB.le]
    exact (div_le_iff₀ hB).mpr ((hf q hq).trans_eq (mul_comm _ _))
  have hX : 1≤x := Real.one_le_exp_iff.mpr (by linarith)
  have hLg : 4≤Real.log x := by unfold x; rwa [Real.log_exp]
  have HH := HK x hX hLg F hF
  have Hlog : Real.log x=u := Real.log_exp u
  rw [Hlog] at HH
  have hEG : B*(prattLabelFirstPrefix N F)=prattLabelFirstPrefix N f := by
    unfold prattLabelFirstPrefix
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _=>by unfold F; field_simp [hB.ne'])
  have hEM : B*(prattLabelPrimeChildModel N F)=prattLabelPrimeChildModel N f := by
    unfold prattLabelPrimeChildModel
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _=>by
      unfold F
      rw [←mul_div_assoc,show B*(f q/B)=f q by field_simp [hB.ne'] ])
  have HE : Real.exp (-u)*x=1 := by unfold x; rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have E : Real.exp (-u)*(B*prattLabelFirstPrefix N F)-
      (B*prattLabelPrimeChildModel N F)/u=
      (Real.exp (-u)*B)*(prattLabelFirstPrefix N F-
        (x/u)*prattLabelPrimeChildModel N F) := by
    have HA' : Real.exp (-u)*B*x=B := by
      rw [show Real.exp (-u)*B*x=(Real.exp (-u)*x)*B by ring,HE,one_mul]
    rw [mul_sub]
    have HX' : Real.exp (-u)*B*(x/u*prattLabelPrimeChildModel N F)=
        (Real.exp (-u)*B*x)*prattLabelPrimeChildModel N F/u := by ring
    rw [HX',HA']
    ring
  change |Real.exp (-u)*prattLabelFirstPrefix N f-prattLabelPrimeChildModel N f/u|≤_
  rw [←hEG,←hEM,E,abs_mul,abs_of_nonneg (by positivity : 0≤Real.exp (-u)*B)]
  exact (mul_le_mul_of_nonneg_left HH (by positivity)).trans_eq
    (by rw [show Real.exp (-u)*B*(K*x*u^(-a))=
      (Real.exp (-u)*x)*((B*K)*u^(-a)) by ring,HE,one_mul])

#print axioms pratt_labels_log_statistic_first
end
end Pratt
