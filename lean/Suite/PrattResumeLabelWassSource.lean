import Suite.PrattResumeLabelTransportSignedSource

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

def prattLabelWassProgressionTerm (s : ℝ) (q r : ℕ) : ℝ :=
  if q∈children r ∧ Real.exp s<(r:ℝ) then prattLabelRootModel r else 0

def prattLabelWassProgressionTail (s : ℝ) (q : ℕ) : ℝ :=
  ∑' r,prattLabelWassProgressionTerm s q r

theorem pratt_label_wass_progression_summable (s : ℝ) (q : ℕ) :
    Summable (prattLabelWassProgressionTerm s q) :=
  Summable.of_nonneg_of_le (fun r=>by unfold prattLabelWassProgressionTerm; split <;>
    first | exact pratt_label_root_model_nonneg _ | exact le_rfl)
    (fun r=>by unfold prattLabelWassProgressionTerm; split <;>
      first | exact le_rfl | exact pratt_label_root_model_nonneg _) pratt_label_root_model_summable

theorem pratt_label_transport_swap (s : ℝ) (f : ℕ→ℝ)
    (hf : ∀ q : ℕ,Real.exp s<(q:ℝ)→f q=0) :
    (∑' r,prattLabelWassChildWeight s f r*prattLabelRootModel r)=
      ∑ q∈prattLabelExpPrimeCut s,f q*prattLabelWassProgressionTail s q := by
  let P := prattLabelExpPrimeCut s
  let t (q r : ℕ) := prattLabelWassProgressionTerm s q r
  have hFin (r : ℕ) : prattLabelWassChildWeight s f r*prattLabelRootModel r=
      ∑ q∈P,f q*t q r := by
    by_cases hr : r.Prime
    · have hNZ : r-1≠0 := by have := hr.two_le; omega
      have hDiv : (r-1).divisors.filter Nat.Prime=children r := by
        ext q
        simp [children,Nat.mem_divisors,Nat.mem_primeFactors,hNZ,and_comm]
      by_cases hR : Real.exp s<(r:ℝ)
      · rw [prattLabelWassChildWeight,if_pos hR,hDiv]
        have HH : (∑ q∈children r,f q)=∑ q∈P.filter (fun q=>q∈children r),f q := by
          symm
          apply Finset.sum_subset (fun q hq=>(Finset.mem_filter.mp hq).2)
          intro q hq hq'
          apply hf q
          apply lt_of_not_ge
          intro HH
          have hqP := child_prime hq
          exact hq' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hqP.pos,Nat.le_floor HH⟩,hqP⟩,hq⟩)
        rw [HH,Finset.sum_mul,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : q∈children r <;> simp [t,prattLabelWassProgressionTerm,hq,hR]
      · rw [prattLabelWassChildWeight,if_neg hR,zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro q _
        simp [t,prattLabelWassProgressionTerm,hR]
    · rw [show prattLabelRootModel r=0 from if_neg hr, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro q _
      unfold t prattLabelWassProgressionTerm
      split <;> simp [prattLabelRootModel,hr]
  simp_rw [hFin]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro q _
    exact tsum_mul_left
  · intro q _
    exact (pratt_label_wass_progression_summable s q).mul_left _

/-- The literal all-moduli weighted absolute discrepancy (wass) in
the Markov section; the source and progression tails are actual primes. -/
theorem pratt_labels_wass_source (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ s : ℝ,4≤s →
      (∑ q∈prattLabelExpPrimeCut s,
        Real.log (q:ℝ)*|prattLabelWassProgressionTail s q-1/(((q:ℝ)-1)*s)|)
          ≤K*s^(-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_transport_signed_source H a ha ha'
  refine ⟨K,hK,?_⟩
  intro s hs
  let P := prattLabelExpPrimeCut s
  let D (q : ℕ) := prattLabelWassProgressionTail s q-1/(((q:ℝ)-1)*s)
  let f (q : ℕ) := if q∈P then (if 0≤D q then 1 else -1)*Real.log (q:ℝ) else 0
  have hF (q : ℕ) (hq : q.Prime) : |f q|≤Real.log (q:ℝ) := by
    have hL := Real.log_natCast_nonneg q
    unfold f
    split
    · split <;> simp [abs_of_nonneg hL]
    · simpa using hL
  have hSupp (q : ℕ) (hq : Real.exp s<(q:ℝ)) : f q=0 := by
    unfold f
    apply if_neg
    intro hP
    have H := (Finset.mem_Icc.mp (Finset.mem_filter.mp hP).1).2
    exact (not_le_of_gt hq) ((Nat.le_floor_iff (Real.exp_pos _).le).mp H)
  have S := HK s hs f hF hSupp
  rw [pratt_label_transport_swap s f hSupp] at S
  have hExact : (∑ q∈P,f q*prattLabelWassProgressionTail s q)-
    prattLabelPrimeChildModel ⌊Real.exp s⌋₊ f/s =
      ∑ q∈P,Real.log (q:ℝ)*|D q| := by
    unfold prattLabelPrimeChildModel
    change (∑ q∈P,f q*prattLabelWassProgressionTail s q)-
      (∑ q∈P,f q/((q:ℝ)-1))/s = _
    rw [Finset.sum_div,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [show f q*prattLabelWassProgressionTail s q-f q/((q:ℝ)-1)/s=f q*D q by
      unfold D
      rw [div_div]
      ring]
    unfold f
    rw [if_pos hq]
    by_cases hD : 0≤D q
    · rw [if_pos hD,abs_of_nonneg hD,one_mul,mul_comm]
    · rw [if_neg hD,abs_of_nonpos (le_of_not_ge hD)]
      ring
  rw [hExact,abs_of_nonneg (Finset.sum_nonneg (fun q _=>
    mul_nonneg (Real.log_natCast_nonneg _) (abs_nonneg _)))] at S
  exact S

#print axioms pratt_labels_wass_source
end
end Pratt
