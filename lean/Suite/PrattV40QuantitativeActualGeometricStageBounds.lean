import Suite.PrattV40QuantitativeActualSourceGeometricStep
import Suite.PrattV40QuantitativeGeometricStageLogCuts
import Suite.PrattV40QuantitativeGeometricStageCap
import Suite.PrattV40QuantitativeMultiClockBlockLength
import Suite.PrattV40QuantitativeShiftedExcessCount

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 500000 in
/-- Real recurrence scales satisfy every numerical premise of the
literal Section 6 induction step. No probabilistic premise occurs. -/
theorem actual_geometric_stage_fills_numeric_bounds (eta τ : ℝ) (hη : 0 < eta)
    (hη1 : eta ≤ 1) (hτ : 0 < τ) :
    ∀ᶠ z : ℝ in atTop, ∀ (A μ : ℝ) (h : ℕ),
      let n := (nextPrattStageBase A:ℝ)
      z ≤ n → 2 ≤ A → 1 ≤ 25*τ*A → 1/2 ≤ μ → μ ≤ A → n^5 ≤ h →
      A ≤ n^2 ∧ SourceStageWindowBounds A n μ eta ∧
      ((sourceStageWindowLengths n μ).card:ℝ) ≤ n ∧
      (∀ l ∈ sourceStageWindowLengths n μ,
        0 < l ∧ 4*l ≤ h ∧ 100*A^2 ≤ l ∧ (l:ℝ) ≤ n^2) ∧
      0 < sourceStageBlockLength n μ ∧ 4*sourceStageBlockLength n μ ≤ h ∧
      (sourceStageBlockLength n μ:ℝ) ≤ n^2 := by
  obtain ⟨z,hz⟩ := eventually_atTop.1 actual_multi_literal_clock_block_length
  filter_upwards [eventually_ge_atTop z] with Z hZ
  intro A μ h n hZn hA hLarge hμ hμA hhh
  have hA1 : 1 ≤ A := by linarith
  have hTwo := nextPrattStage_base_ge A hA1
  change 2*A ≤ n at hTwo
  have hn : 2 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  let v := Real.log n
  let k := ⌈μ⌉₊
  let N := sourceMultiPrefixLength n μ
  let s := ⌈10*v/μ⌉₊
  let J := ⌊v/μ⌋₊
  let B := sourceStageBlockLength n μ
  let scale := fun j : ℕ => (1000:ℝ)^j*n
  have hv := nextPrattStage_log_lower A
  change Real.exp (10*A) ≤ v at hv
  obtain ⟨hv0,hvn,hlog⟩ := actual_geometric_stage_log_cuts A hA1
  change 0 < v at hv0
  change v ≤ n at hvn
  change 2*A ≤ Real.log (Real.sqrt v) at hlog
  have hμ0 : 0 < μ := by linarith
  have hV2 : A^2 ≤ v := by
    have q := Real.pow_div_factorial_le_exp (10*A) (by linarith : 0 ≤ 10*A) 2
    norm_num at q
    nlinarith
  have hμroot : μ ≤ Real.sqrt v := hμA.trans ((Real.le_sqrt (by linarith) hv0.le).mpr hV2)
  obtain ⟨hTopLog,hClock⟩ := hz n (hZ.trans hZn) μ hμ hμroot
  change Real.log (scale (k-1)) ≤ (5/4)*v at hTopLog
  change (B:ℝ) < n^2 at hClock
  have hBdef : B = N (k-1)+s+J := rfl
  have hscale (i : ℕ) : v ≤ scale i := by
    refine hvn.trans ?_
    have hpow := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1000) (n:=i)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hn0.le
  have hscPos (i : ℕ) : 0 < scale i := hv0.trans_le (hscale i)
  have hscN (i : ℕ) (hi : i < k) : scale i ≤ n^2 := by
    have hidx : i ≤ k-1 := by omega
    have H1 : scale i ≤ scale (k-1) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hidx) hn0.le
    refine H1.trans ((Real.log_le_log_iff (hscPos _) (by positivity)).mp ?_)
    rw [Real.log_pow]
    push_cast
    linarith
  have hA2 : A ≤ n^2 := by nlinarith
  have hn5 : n^2 ≤ n^5 := by
    have H : 1 ≤ n^3 := one_le_pow₀ (by linarith : 1 ≤ n)
    nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ n^2 by positivity)]
  have hN (j : ℕ) (hj : j < k) : N j ≤ N (k-1) :=
    literal_geometric_stage_group_lengths n μ hn0 hμ0 j (k-1) (by omega)
  have hk : 0 < k := by
    by_contra! hk
    have H : μ ≤ (k:ℝ) := Nat.le_ceil _
    have he : k = 0 := by omega
    rw [he,Nat.cast_zero] at H
    linarith
  have hv4 : 4 ≤ v := by
    have H := nextPrattStage_previous_cap_small A v hA1 hv
    linarith
  have hVbudget := source_multi_short_clock v μ hv4 hμ hμroot
  have hUp := actual_next_stage_upper_window_budgets A v (scale 0) μ eta hA1 hv (hscale 0)
    hμ hη.le hη1
  have hCap := literal_window_prior_cap_width A v (scale 0) μ eta n hA1 hv hvn hTwo
    (hscale 0) (hscN 0 hk) hη hη1
  have hBounds : SourceStageWindowBounds A n μ eta := by
    refine ⟨hv0,hlog,hA2.trans hn5,?_,?_⟩
    · intro j hj
      have hs := hscale j
      have hc := literal_window_prior_cap_width A v (scale j) μ eta n hA1 hv hvn hTwo
        hs (hscN j hj) hη hη1
      have hu := actual_next_stage_upper_window_budgets A v (scale j) μ eta
        hA1 hv hs hμ hη.le hη1
      have hp := source_multi_prefix_window_length (scale j) μ hμ (hscPos j).le
      have hm := source_prefix_scaled_length_upper (scale j) μ hμ0 (hscPos j).le
      have hm' : μ*(N j:ℝ) ≤ 5*scale j := by
        have hV := nextPrattStage_previous_cap_small A v hA1 hv
        have hS := hscale j
        change μ*(N j:ℝ) ≤ 4*scale j+μ at hm
        linarith
      exact ⟨hN j hj,hscPos j,hc.1,hp.1,by simpa [mul_comm] using hu.1,hm'⟩
    · change _ ∧ 10*v ≤ μ*s ∧ ((s+J:ℕ):ℝ)*A+eta*v/2 ≤ v^2 ∧ μ*((s+J:ℕ):ℝ) ≤ 12*v
      refine ⟨hCap.2,?_,by simpa [s,J,mul_comm] using hUp.2,?_⟩
      · exact hVbudget.2.2.1
      · have hh := source_continuation_scaled_length_upper v μ hμ0 hv0.le
        have hV := nextPrattStage_previous_cap_small A v hA1 hv
        have hh' : μ*((s+J:ℕ):ℝ) ≤ 11*v+μ := by simpa [s,J,Nat.cast_add] using hh
        linarith
  have hCards : ((sourceStageWindowLengths n μ).card:ℝ) ≤ n := by
    have H : (sourceStageWindowLengths n μ).card ≤ k+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (Finset.card_range k)) 1)
    have H' : ((sourceStageWindowLengths n μ).card:ℝ) ≤ k+1 := by exact_mod_cast H
    have hkU : (k:ℝ) < μ+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hLenOld := source_old_deficiency_windows_long A v (scale 0) μ hA1 hv (hscale 0) hμ0 hμA
  have hS0 : 0 < s := by
    have H : (100*A^2:ℝ) ≤ s := hLenOld.1
    apply Nat.pos_of_ne_zero
    intro he
    have H' : (s:ℝ) = 0 := by exact_mod_cast he
    rw [H'] at H
    have hsq : 0 < A^2 := by positivity
    linarith
  have hB0 : 0 < B := by rw [hBdef]; omega
  have hn4 : 4*n^2 ≤ n^5 := by
    have H : 4 ≤ n^3 := by
      have HH := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 3
      norm_num at HH
      linarith
    nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ n^2 by positivity)]
  have hB4 : 4*B ≤ h := by
    have hB' : (4:ℝ)*B ≤ h := (mul_le_mul_of_nonneg_left hClock.le (by norm_num)).trans (hn4.trans hhh)
    exact_mod_cast hB'
  refine ⟨hA2,hBounds,hCards,?_,hB0,hB4,hClock.le⟩
  intro l hl
  have hCases : l=s ∨ ∃ i < k,l=N i := by
    simp only [sourceStageWindowLengths,Finset.mem_insert,Finset.mem_image,Finset.mem_range] at hl
    rcases hl with hEq | ⟨i,hi,hEq⟩
    · exact Or.inl hEq
    · exact Or.inr ⟨i,hi,hEq.symm⟩
  have H : (100*A^2:ℝ) ≤ l ∧ l ≤ B := by
    rcases hCases with he | ⟨i,hi,he⟩
    · rw [he,hBdef]
      exact ⟨hLenOld.1,by omega⟩
    · rw [he,hBdef]
      have H := source_old_deficiency_windows_long A v (scale i) μ hA1 hv (hscale i) hμ0 hμA
      exact ⟨H.2,(hN i hi).trans (by omega)⟩
  have hl0 : 0 < l := by
    apply Nat.pos_of_ne_zero
    intro he
    have he' : (l:ℝ) = 0 := by exact_mod_cast he
    have H' := H.1
    rw [he'] at H'
    have hsq : 0 < A^2 := by positivity
    linarith
  exact ⟨hl0,(Nat.mul_le_mul_left _ H.2).trans hB4,H.1,
    (Nat.cast_le.mpr H.2).trans hClock.le⟩

#print axioms actual_geometric_stage_fills_numeric_bounds
end
end QuantitativePratt
