import Suite.PrattResumeLabelLargeWeightCutoff
import Suite.PrattResumeHeightRealDyadic

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- The actual small label-cost at almost every root on a real dyad;
    this is the exact companion-paper input used by labels §3. No H. -/
theorem pratt_label_dyadic_sparse_large_weight (D : ℝ) (hD : 0<D) :
    ∃ C : ℝ, 1≤C ∧ ∀ᶠ x : ℝ in atTop,
      let T := Real.log (Real.log x)
      ∃ E : Finset ℕ, (E.card:ℝ)≤(188*(2:ℝ)^D+1)*(x/(Real.log x)^D) ∧
      ∀ p∈Finset.Icc (⌊x⌋₊+1) ⌊2*x⌋₊, p.Prime → p∉E →
      ∀ Z : ℝ, 0<Z → C*T*Real.log T≤Z →
      ∀ f : ℕ→ℝ, (∀ q : ℕ, (q:ℝ)<Real.exp Z → f q=0) →
      (∀ q, q.Prime → |f q|≤1) →
      |labelCost f p|≤(C*T+1)*Real.log p/Z := by
  obtain ⟨C,hC,H⟩:=pratt_manuscript_real_dyadic_height D hD
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with x hx
  let T := Real.log (Real.log x)
  let E := prattRealDyadicHeightExceptions x C
  refine ⟨E,hx,?_⟩
  intro p hp hp' hpE Z hZ hTZ f hf hF
  let Y := ⌈Real.exp Z⌉₊
  have hYS : prattSourceCutoff C T≤Y := Nat.ceil_mono (Real.exp_le_exp.mpr hTZ)
  have hM : (cutoffHeight (prattSourceCutoff C T) p:ℝ)≤C*T := by
    apply le_of_not_gt
    intro hBad
    apply hpE
    change p∈(Finset.Icc (⌊x⌋₊+1) ⌊2*x⌋₊).filter _
    exact Finset.mem_filter.mpr ⟨hp,hp',hBad⟩
  have hM' : (cutoffHeight Y p:ℝ)≤C*T := (show
    (cutoffHeight Y p:ℝ)≤cutoffHeight (prattSourceCutoff C T) p by
      exact_mod_cast cutoffHeight_antitone_prime p _ _ hp' hYS).trans hM
  have hf' : ∀ q<Y,f q=0 := fun q hq=>hf q ((Nat.lt_ceil).mp hq)
  have hYSparse : ∀ q, Y≤q → q.Prime → Z≤Real.log (q:ℝ) := by
    intro q hq hq'
    have H : Real.exp Z≤(q:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq : (Y:ℝ)≤q)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) H
  apply (pratt_label_large_weight_actual_cutoff f Y Z hZ hf' hF hYSparse _ p hp' le_rfl).trans
  apply div_le_div_of_nonneg_right _ hZ.le
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
  push_cast
  linarith

#print axioms pratt_label_dyadic_sparse_large_weight
end
end Pratt
