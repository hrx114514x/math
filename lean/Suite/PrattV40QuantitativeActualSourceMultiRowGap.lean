import Suite.PrattV40QuantitativeActualSurvivingPivotGap
import Suite.PrattV40QuantitativeActualProjectedBadPivot
import Suite.PrattV40QuantitativeVirtualFullMarkTables
import Suite.PrattV40QuantitativeActualMultiDyadRowAssembly
import Suite.PrattV40QuantitativeActualMultiRowReorder

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 950000 in
/-- Literal Section 5 uniform one-row lemma, using only the elementary
dyadic-prime estimates. This is exactly the input for the checked §6
all-stage theorem. -/
theorem actual_source_multi_row_gap (eta : ℝ) (hη : 0 < eta) (hη' : eta < 1/100)
    (hEta : 4*eta < 1/30) : sourceMultiRowGap eta (1/67108864) := by
  have hR := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hz : ∀ᶠ n : ℕ in atTop, ∀ (μ y : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime),
      1/2 ≤ μ → μ ≤ Real.sqrt (Real.log n) →
      2*((1000:ℝ)^(⌈μ⌉₊-1)*(n:ℝ)) ≤ y → sourceAllPrimesThrough P y →
      ∀ b : Pratt.PrattFKLState P,
      (∑' t : SmoothHistory P hP (sourceStageBlockLength n μ) b,
        if sourceMultiWordAdmissible n μ eta (smoothHistoryWord hP (sourceStageBlockLength n μ) b t)
        then smoothHistoryWeight hP (sourceStageBlockLength n μ) b t else 0) ≤
          ENNReal.ofReal (1-1/67108864) := by
    filter_upwards [actual_multi_surviving_pivot_gap eta hη',
      source_projected_bad_pivot_set_card,actual_virtual_full_mark_tables_energy eta hη',
      actual_multi_row_from_dyad_bad_sets eta hη hEta,hR.eventually actual_multi_literal_clock_block_length,
      eventually_ge_atTop (4:ℕ)] with n hGap hBad hMark hRow hClock hn4
    intro μ y P hP hμ hμ' hy hPy b
    let k := ⌈μ⌉₊
    let N := sourceMultiPrefixLength n μ
    let K := N (k-1)
    let s := ⌈10*Real.log n/μ⌉₊
    let J := ⌊Real.log n/μ⌋₊
    let m := s+J
    let nk := (1000:ℕ)^(k-1)*n
    let T := sourceTargetPrimeUnion n k
    let L := P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n)
    have hn0 : 0 < n := by omega
    have hnR : (0:ℝ) < n := by exact_mod_cast hn0
    have hm0 : 0 < μ := by linarith
    have ht := source_target_union_inside_cutoff n k P y hPy hy
    have hT (i : ℕ) (hi : i < k) : sourceTargetPrimeInterval n i ⊆ P := by
      intro p hp
      exact ht (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,hp⟩)
    have hY2 : 2 ≤ y := by
      have hp : (1:ℝ) ≤ (1000:ℝ)^(k-1) := one_le_pow₀ (by norm_num)
      have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn4
      nlinarith [mul_le_mul_of_nonneg_right hp hnR.le]
    have hLP : L ⊆ P := Finset.filter_subset _ _
    have hL : ∀ p ∈ L,p.Prime := fun p hp => hP p (hLP hp)
    have h2L : 2 ∈ L := source_virtual_prime_member_two y n hPy hY2 (by exact_mod_cast hn4)
    letI hzL : ∀ p : L, NeZero p.val := fun p => ⟨(hL p.val p.property).ne_zero⟩
    letI hFintypeL : Fintype (Pratt.PrattFKLState L) := inferInstance
    have hTop := (hClock μ hμ hμ').1
    have hnc : (nk:ℝ) = (1000:ℝ)^(k-1)*n := by dsimp [nk]; push_cast; rfl
    rw [← hnc] at hTop
    have hnk : 0 < nk := by positivity
    obtain ⟨hk,hK,hJ⟩ := source_multi_group_and_time_cutoffs n μ hn4 hμ hμ'
    let hpT (p : ℕ) (hp : p ∈ T) := (source_target_union_primes n k p hp).1
    let U := fun c => sourceVirtualSingleMarkTable hL h2L m c n eta s J T hpT
    let M := fun c => sourceVirtualPairMarkTable hL h2L m c n eta s J T hpT
    have Hmark (c : Pratt.PrattFKLState L) :
        (∑ p : T,((U c p).card:ℝ)/p.val) ≤ Real.exp ((5/100)*Real.log n) ∧
        (∑ e : orderedDistinctPrimeGrid T,((M c e).card:ℝ)/((e.val.1:ℝ)*e.val.2)) ≤
          Real.exp ((5/100)*Real.log n) :=
      hMark L hL h2L m c T nk s J (fun p hp => let H := source_target_union_primes n k p hp;
        ⟨H.1,H.2.2⟩) hnk hTop le_rfl hJ
    let D (i : ℕ) : Finset (ℕ → ℕ) := if hi : i < k then
      sourceExtendedBadAssignmentGrid (sourceTargetPrimeInterval n i)
        (sourceBadProjectedPivotPredicate n k i hn0 hi U M) else ∅
    let Ti (i : ℕ) := if i < k then Pratt.prattSparsePrimeDyad ((1000:ℕ)^i*n) else ∅
    have hTi (i : ℕ) (hi : i < k) : Ti i = sourceTargetPrimeInterval n i := by
      dsimp only [Ti]
      rw [if_pos hi,source_target_interval_eq_sparse_dyad]
    have hTiSub (i : ℕ) : Ti i ⊆ P := by
      by_cases hi : i<k
      · rw [hTi i hi]
        exact hT i hi
      · simp [Ti,hi]
    have hBad' (i : ℕ) (hi : i ∈ Finset.range k) :
        ((D i).card:ℝ) ≤ ((∏ p ∈ Ti i,p:ℕ):ℝ)*Real.exp (-(((1000:ℕ)^i*n:ℕ):ℝ)/30) := by
      have hi' := Finset.mem_range.mp hi
      rw [hTi i hi']
      dsimp only [D]
      rw [dif_pos hi']
      exact hBad μ hμ hμ' i hi' hn0 L hL
        (fun p hp => (Finset.mem_filter.mp hp).2) U M (fun c => (Hmark c).1) (fun c => (Hmark c).2)
    have hN (i : ℕ) (hi : i ∈ Finset.range k) : N i ≤ K :=
      literal_geometric_stage_group_lengths n μ hnR hm0 i (k-1) (by have := Finset.mem_range.mp hi; omega)
    have Hrow := hRow P hP (hLP h2L) μ b hk hN hTiSub D hBad'
    rw [actual_source_word_multi_row_reordered hP n μ eta b]
    apply Hrow
    intro x hx hGood
    let q := smoothHistoryEndpoint hP K b x
    let Q := (Finset.range k).filter (fun i => sourceMultiPrefixWord n (((1000:ℕ)^i*n:ℕ):ℝ) eta
      ((smoothHistoryWord hP K b x).drop (K-N i)))
    let hQ : Q ⊆ Finset.range k := Finset.filter_subset _ _
    have hGood' (i : ℕ) (hi : i ∈ Q) :
      actualTargetVector (sourceTargetPrimeInterval n i) (hT i (Finset.mem_range.mp (hQ hi))) q ∉
        sourceExtendedBadAssignmentGrid (sourceTargetPrimeInterval n i)
          (sourceBadProjectedPivotPredicate n k i hn0 (Finset.mem_range.mp (hQ hi)) U M) := by
      have h := hGood i (hQ hi) (Finset.mem_filter.mp hi).2
      have hi' := Finset.mem_range.mp (hQ hi)
      have hEq : Ti i = sourceTargetPrimeInterval n i := hTi i hi'
      have he := h
      dsimp only [D] at he
      rw [dif_pos hi'] at he
      -- The target-coordinate proof irrelevance is handled by the
      -- literal finite target-vector definition, not a distribution assumption.
      unfold actualTargetVector at he ⊢
      have vEq : (fun p => if h : p ∈ Ti i then normalizedFKLState q ⟨p,hTiSub i h⟩ else 0) =
          (fun p => if h : p ∈ sourceTargetPrimeInterval n i then normalizedFKLState q
            ⟨p,hT i hi' h⟩ else 0) := by
        funext p
        by_cases hmem : p ∈ Ti i
        · have H : p ∈ sourceTargetPrimeInterval n i := by rwa [hEq] at hmem
          simp only [dif_pos hmem,dif_pos H]
        · have H : p ∉ sourceTargetPrimeInterval n i := by rwa [hEq] at hmem
          simp only [dif_neg hmem,dif_neg H]
      exact fun h => he (vEq.symm ▸ h)
    obtain ⟨A⟩ := source_build_retained_at_actual_pivot hP hLP n k hn0 Q hQ hT q U M hGood'
    exact hGap P L hLP hP hL h2L rfl μ hμ hμ' m q Q hn0 hQ hT hx le_rfl A
  obtain ⟨N,hN⟩ := eventually_atTop.1 hz
  exact ⟨N,fun n μ y P hP hn => hN n (by exact_mod_cast hn) μ y P hP⟩

#print axioms actual_source_multi_row_gap
end
end QuantitativePratt
