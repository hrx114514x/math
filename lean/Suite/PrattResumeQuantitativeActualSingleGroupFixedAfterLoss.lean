import Suite.PrattResumeQuantitativeActualRetainedSingleGroupSplit
import Suite.PrattResumeQuantitativeActualRetainedAfterSecondMoment
import Suite.PrattResumeQuantitativeActualBeforeAfterSurvival
import Suite.PrattV40QuantitativeActualRetainedParentRecipLoad

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1000000 in
/-- A literal one-group retained terminal, with positive fixed extra loss after its first tested clock. -/
theorem actual_multi_single_group_fixed_after_loss (eta : ℝ) (hη : eta < 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (P L : Finset ℕ) (hLP : L ⊆ P)
      (hP : ∀ p ∈ P,p.Prime) (hL : ∀ p ∈ L,p.Prime) (h2 : 2 ∈ L)
      (hLdef : L = P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n))
      (μ : ℝ) (hμ : 1/2 ≤ μ) (hμ' : μ ≤ Real.sqrt (Real.log n))
      (m : ℕ) (b : Pratt.PrattFKLState P) (Q : Finset ℕ) (hn : 0<n),
      let k := ⌈μ⌉₊
      let s := ⌈10*Real.log n/μ⌉₊
      let J := ⌊Real.log n/μ⌋₊
      let T := sourceTargetPrimeUnion n k
      let c := restrictFKLState hLP b
      let G (c : Pratt.PrattFKLState L) := sourceMultiVirtualFinset hL h2 m c n eta s
      let ρ (c : Pratt.PrattFKLState L) := fun t : SmoothHistory L hL m c => (smoothHistoryWeight hL m c t).toReal
      let C (c : Pratt.PrattFKLState L) (j : ℕ) := sourceActualSolidOffset hL m c j
      let hpT := fun p hp => (source_target_union_primes n k p hp).1
      let U := fun c => sourceFullSingleClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      let M := fun c => sourceFullPairClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      ∀ (hQ : Q ⊆ Finset.range k) (hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P),
      k ≤ 2*Q.card → s+J ≤ m →
      ∀ A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M,
      ∀ g : ℕ, Q={g} → 2≤J → (J:ℝ)/n≤1/384 → 1/2≤∑ t∈G c,ρ c t →
      ∃ p∈sourceRetainedParentGroups A g,
        let Z := fun t=>natResidueHit p.val (normalizedFKLState b p) (C c (s+1) t)
        (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
         then smoothHistoryWeight hP m b t else 0) ≤
          ENNReal.ofReal ((∑ t∈(G c).filter (fun t=>Z t=0),ρ c t)-1/1207959552) := by
  filter_upwards [actual_multi_retained_after_second_moment eta hη,
    source_multi_actual_interval_budgets,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))),
    eventually_ge_atTop (24:ℕ)] with n hK hG hLog hn24
  intro P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn k s J T c G ρ C hpT U M hQ hT hKQ hFit A
    g hg hJ hRemove hMass
  let R := sourceRetainedParentGroups A g
  let W := (Finset.range J).image (fun j=>s+j+1)
  let F := R.product W
  have hf : (Q.biUnion (sourceRetainedParentGroups A)).product W = F := by
    simp [hg,F,R]
  have hlo := source_multi_short_clock (Real.log n) μ hLog hμ hμ'
  have hLoad := source_actual_retained_parent_reciprocal_load A J s (by linarith) hKQ
    hlo.1 hlo.2.1 (fun i hi=>⟨(hG μ hμ hμ' i (Finset.mem_range.mp (hQ hi))).1,
      (hG μ hμ hμ' i (Finset.mem_range.mp (hQ hi))).2.1⟩)
  dsimp only at hLoad
  change 1/96 ≤ (∑ i∈(Q.biUnion (sourceRetainedParentGroups A)).product W,(1:ℝ)/i.1.val) ∧
      (∑ i∈(Q.biUnion (sourceRetainedParentGroups A)).product W,(1:ℝ)/i.1.val)≤6 at hLoad
  rw [hf] at hLoad
  have hgQ : g∈Q := by simp [hg]
  obtain ⟨p,D,hp,hptime,hDF,hsmall,hLD,hLate,hSingleP,hSingleD,hPair⟩ :=
    actual_multi_retained_single_group_split hLP hP hL h2 n hn24 eta m b k s J hJ hRemove hFit
      Q hQ hT hn A g hgQ hLoad.1
  let F₀ : Finset (P×ℕ) := {(p,s+1)}
  let V := ∑ a∈D,(1:ℝ)/a.1.val
  have htest (a : P×ℕ) (ha : a∈F) : (n:ℝ)≤a.1.val ∧ a.2≤m := by
    obtain ⟨hq,ht⟩ := Finset.mem_product.mp ha
    have hpT := source_target_union_primes n k a.1.val (source_retained_member_in_global A hgQ hq)
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
    exact ⟨by exact_mod_cast hpT.2.1,by have := Finset.mem_range.mp hj; omega⟩
  have htest₀ (a : P×ℕ) (ha : a∈F₀) : (n:ℝ)≤a.1.val ∧ a.2≤m := by
    have e : a=(p,s+1) := Finset.mem_singleton.mp ha
    subst a
    exact htest _ hptime
  have hDglobal : D⊆(Q.biUnion (sourceRetainedParentGroups A)).product W := by
    rw [hf]
    exact hDF
  have hM2 := hK P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn hQ hT hKQ hFit A D hDglobal hMass
  have hV : V≤6 := (Finset.sum_le_sum_of_subset_of_nonneg hDF
    (fun (a : P×ℕ) _ _=>show 0≤(1:ℝ)/a.1.val by positivity)).trans hLoad.2
  have hV0 : 0≤V := Finset.sum_nonneg (fun _ _=>by positivity)
  have hV2 : V^2≤(6:ℝ)^2 := pow_le_pow_left₀ hV0 hV 2
  have h128 : (∑ t∈G c,ρ c t*
    (∑ a∈D,natResidueHit a.1.val (normalizedFKLState b a.1) (C c a.2 t))^2)≤128 := by
    change _≤5*V/4+3*V^2+2 at hM2
    linarith only [hM2,hV,hV2]
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hEta : eta≤1/2 := by linarith
  have hF₀load : (∑ a∈F₀,(1:ℝ)/a.1.val)≤1/24 := by simpa [F₀] using hsmall
  have E := actual_multi_unmarked_before_after_survival hLP hP hL h2 m b n eta s hn1 hEta hLdef
      F₀ D htest₀ (fun a ha=>htest a (hDF ha)) 128 (by norm_num) hMass hF₀load
  have E' := E (by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · have e : a=(p,s+1) := Finset.mem_singleton.mp ha
        subst a
        exact hSingleP
      · exact hSingleD a ha) (by
      intro a ha d hd
      have e : a=(p,s+1) := Finset.mem_singleton.mp ha
      subst a
      exact hPair d hd) h128
  refine ⟨p,hp,E'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have he : (1:ℝ)/1207959552 = ((1/384)/8)^2/128 := by norm_num
  have hd : (1:ℝ)/384≤V := hLD
  have hq : ((1/384:ℝ)/8)^2≤(V/8)^2 :=
    pow_le_pow_left₀ (by norm_num) (div_le_div_of_nonneg_right hd (by norm_num)) 2
  dsimp only at E'
  simp only [F₀,Finset.sum_singleton]
  change _-(V/8)^2/128 ≤ _-1/1207959552
  rw [he]
  linarith only [hq]

#print axioms actual_multi_single_group_fixed_after_loss
end
end QuantitativePratt
