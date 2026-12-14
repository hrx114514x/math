import Suite.PrattResumeEarlyConcreteCodeCover
import Suite.PrattResumeEarlyCodeBudgets
import Suite.PrattResumeEarlyAbsorptionMargin
import Suite.PrattResumeIteratesEarlyPrimeUpperExact

namespace Pratt
open Set Classical Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- The actual source series needed in iterates §early, using the
given progression hypothesis P, the elementary prime-count and affine
sieves, and the verified last-long-word compensation. -/
theorem pratt_early_source_series_from_P (P : PrattProgressionP) :
    PrattEarlySourceSeries := by
  intro z hz σ hσ
  obtain ⟨c,hc,Good,hSparse,hGood⟩ := pratt_early_sparse_gate_from_parallel_moment
  have hGate : PrattEarlyIntermediateGate Good := hGood
  obtain ⟨I,C_R,hCR,hRow⟩ := pratt_early_retained_long_suffix_uniform Good hGate
  obtain ⟨I',hSmall'⟩ := pratt_early_retained_long_suffix_tends_zero Good hGate
  let L := max I I'
  have hRet (q : ℕ) (hq : q.Prime) :
      Summable (fun i : ℕ=>if L ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0) := by
    apply (hRow q hq).1.of_nonneg_of_le
    · intro i
      split
      · exact pratt_early_retained_long_suffix_dyad_nonneg _ _ _
      · rfl
    · intro i
      by_cases hi : L ≤ i
      · have hi' : I ≤ i := (le_max_left _ _).trans hi
        simp only [if_pos hi,if_pos hi',le_refl]
      · simp only [if_neg hi]
        split
        · exact pratt_early_retained_long_suffix_dyad_nonneg _ _ _
        · rfl
  obtain ⟨ε₀,τ,η,he0,ht,hη,hCoef⟩ := pratt_early_absorption_margin z σ hz.1 hσ
  let ε := min ε₀ (τ/z)
  have hε : 0<ε := lt_min he0 (div_pos ht hz.1)
  have hSmall : ∀ᶠ q : ℕ in atTop,q.Prime →
      (∑' i,if L ≤ i then prattEarlyRetainedLongSuffixDyad Good q i else 0)≤ε := by
    filter_upwards [hSmall' ε hε] with q H hq
    obtain ⟨hSum,hT⟩ := H hq
    refine ((hRet q hq).tsum_le_tsum (fun i=>?_ ) hSum).trans hT
    by_cases hi : L ≤ i
    · have hi' : I' ≤ i := (le_max_right _ _).trans hi
      simp only [if_pos hi,if_pos hi',le_refl]
    · simp only [if_neg hi]
      split
      · exact pratt_early_retained_long_suffix_dyad_nonneg _ _ _
      · rfl
  have hσ0 := hz.1.trans hσ
  have hMargin : z*(1/σ+ε)+z*ε≤1-η := by
    have he := min_le_left ε₀ (τ/z)
    have ht' : z*ε≤τ := by
      rw [mul_comm]
      exact (le_div_iff₀ hz.1).mp (min_le_right _ _)
    exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left he _) hz.1.le) ht').trans hCoef
  let B := 1000001+∑ i∈Finset.range L,prattEarlyDyadLog i
  have hB : 1000000≤B := by
    have H : 0≤∑ i∈Finset.range L,prattEarlyDyadLog i :=
      Finset.sum_nonneg (fun i _=>Real.log_natCast_nonneg ((2:ℕ)^i))
    dsimp [B]
    linarith only [H]
  have hI (i : ℕ) (hi : i < L) : prattEarlyDyadLog i<B := by
    have H : prattEarlyDyadLog i≤∑ j∈Finset.range L,prattEarlyDyadLog j :=
      Finset.single_le_sum (f:=prattEarlyDyadLog) (fun i _=>Real.log_natCast_nonneg ((2:ℕ)^i))
        (Finset.mem_range.mpr hi)
    dsimp [B]
    linarith only [H]
  let K := 136+32*(4*(1+B)^(4/3:ℝ)+B)
  have hK : 0<K := by
    have hB0 : 0≤B := (by norm_num : (0:ℝ)≤1000000).trans hB
    dsimp [K]
    positivity
  obtain ⟨C,hPay⟩ := pratt_early_code_budgets P Good c z σ ε K L hc hz.1 hz.2 hσ0 hε hK
    hGate hSparse hRet hSmall
  refine (pratt_early_series_from_uniform_absorption z σ C η hz.1.le hη ?_).1
  intro N
  have hCover := pratt_early_truncated_cover_bound z σ hz.1.le N
    (prattEarlyCodes Good K L N) prattEarlyCodeDecode (prattEarlyCodePay z σ)
    (fun c _=>pratt_early_code_pay_nonneg z σ hz.1.le c)
    (fun t ht=>pratt_early_concrete_code_cover Good z σ B hz.1.le hz.2.le hσ0.le hB L N hI t ht)
  exact (hCover.trans (hPay N)).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hMargin (Finset.sum_nonneg (fun q _=>pratt_early_series_term_nonneg z σ hz.1.le q))) C)

#print axioms pratt_early_source_series_from_P
end
end Pratt
