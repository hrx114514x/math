import Suite.PrattV40QuantitativeActualFixedPivotCrossBudget
import Suite.PrattV40QuantitativeActualFixedPivotSameBudget
import Suite.PrattV40QuantitativeActualMultiRetainedMarkGate
import Suite.PrattV40QuantitativeActualRetainedParentRecipLoad
import Suite.PrattV40QuantitativeSourceMultiCutoff
import Suite.PrattV40QuantitativeMultiWeightedMoments

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

private theorem restricted_pair_debit {I : Type*} (R D : Finset I) (hD : D⊆R)
    (A : Finset (I×I)) (E : I→I→Prop) [∀ i j,Decidable (E i j)]
    (J : I→I→ℝ) (hnon : ∀ i j,0≤J i j)
    (hA : ∀ i∈D,∀ j∈D, (i,j)∈A ↔ E i j) :
    (∑ i∈D,∑ j∈D,if (i,j)∈A then J i j else 0) ≤
      ∑ i∈R,∑ j∈R,if E i j then J i j else 0 := by
  calc
    _ = ∑ i∈D,∑ j∈D,if E i j then J i j else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : E i j <;> simp [hA i hi j hj,h]
    _ ≤ ∑ i∈D,∑ j∈R,if E i j then J i j else 0 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hD
        (fun j _ _=>by split <;> simp [hnon]))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hD
      (fun i _ _=>Finset.sum_nonneg (fun j _=>by split <;> simp [hnon]))


set_option maxHeartbeats 1000000 in
/-- True second moment for every subset of the retained literal clock block. -/
theorem actual_multi_retained_after_second_moment (eta : ℝ) (hη : eta < 1/100) :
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
      let F := (Q.biUnion (sourceRetainedParentGroups A)).product
        ((Finset.range J).image (fun a=>s+a+1))
      ∀ D : Finset (P×ℕ), D ⊆ F → 1/2 ≤ ∑ t∈G c,ρ c t →
        (∑ t∈G c,ρ c t*(∑ a∈D,natResidueHit a.1.val (normalizedFKLState b a.1) (C c a.2 t))^2) ≤
          5*(∑ a∈D,(1:ℝ)/a.1.val)/4+3*(∑ a∈D,(1:ℝ)/a.1.val)^2+2 := by
  have hR := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [actual_fixed_pivot_cross_prime_budget eta hη,
    hR.eventually (actual_fixed_pivot_same_prime_budget eta hη),
    source_multi_actual_interval_budgets,eventually_ge_atTop (4:ℕ),
    hR.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))),
    hR.eventually actual_multi_literal_clock_block_length] with n hCross hSame hGr hn4 hv4 hClock
  intro P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn k s J T c G ρ C hpT U M hQ hT hKQ hFit A
  let S := sourceRetainedParentGroups A
  let R := Q.biUnion S
  let W := (Finset.range J).image (fun a => s+a+1)
  let F := R.product W
  let B := sourceIsParentMarkedPair hP b (M c)
  let d (i j : P×ℕ) := sourceFiniteJointMass (G c) (ρ c) (C c i.2) (C c j.2)
    i.1.val j.1.val (normalizedFKLState b i.1) (normalizedFKLState b j.1)
  letI hz : ∀ p : P, NeZero p.val := fun p => ⟨(hP _ p.property).ne_zero⟩
  let X := sourceParentPivotDigit hP b
  let mark (i j : P×ℕ) := (X i.1,X j.1) ∈ sourcePairMarkDigits (G c)
    i.1.val j.1.val (ρ c) (C c i.2) (C c j.2)
  let nk := (1000:ℕ)^(k-1)*n
  have hnk : 1 ≤ nk := Nat.succ_le_of_lt (Nat.mul_pos (pow_pos (by decide) _) hn)
  have hTop := (hClock μ hμ hμ').1
  have hN : (nk:ℝ) = (1000:ℝ)^(k-1)*n := by dsimp [nk]; push_cast; rfl
  rw [← hN] at hTop
  obtain ⟨hk,hK,hJ⟩ := source_multi_group_and_time_cutoffs n μ hn4 hμ hμ'
  have hJ' : (W.card:ℝ) ≤ 2*Real.log n := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (fun _ _ e => by omega),Finset.card_range]
    exact hJ
  have hR (p : P) (hp : p ∈ R) : p.val ∈ T := by
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
    exact source_retained_member_in_global A hi hp
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hSel (p : P) (hp : p ∈ R) : p.val ∉ L ∧ (n:ℝ) ≤ p.val ∧ p.val ≤ 2*nk := by
    obtain ⟨hpr,hlo,hhi⟩ := source_target_union_primes n k p.val (hR p hp)
    have HH : (n:ℝ) ≤ p.val := by exact_mod_cast hlo
    refine ⟨?_,HH,hhi⟩
    rw [hLdef]
    exact source_target_prime_outside_low n hn1 P p.val HH
  have hw (j : ℕ) (hj : j ∈ W) : s ≤ j ∧ j ≤ m := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    have Ha := Finset.mem_range.mp ha
    omega
  have hSameB := hSame P L hLP hP hL h2 m b R W nk s hnk hTop hSel hw hJ'
  have hCrossB := hCross P L hLP hP hL h2 m b k s J Q hQ hT hn hFit hTop hJ hK A
  intro F' D hD hMass
  change D ⊆ F at hD
  let z := fun t (a : P×ℕ)=>natResidueHit a.1.val (normalizedFKLState b a.1) (C c a.2 t)
  let u := fun a : P×ℕ=>(1:ℝ)/a.1.val
  let Ss := (D.product D).filter (fun a=>a.1.1=a.2.1 ∧ a.1.2≠a.2.2)
  let Bs := (D.product D).filter (fun a=>B a.1.1 a.2.1)
  have hs (i : P×ℕ) (hi : i∈D) :
      |(∑ t∈G c,ρ c t*z t i)-(∑ t∈G c,ρ c t)*u i|≤u i/4 := by
    obtain ⟨hp,ht⟩ := Finset.mem_product.mp (hD hi)
    obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp hp
    have H := source_retained_parent_single_unmarked A a ha i.1 hp
    have H' := source_full_single_marks_avoid_time (G c) (ρ c) (C c) hP hpT b i.1
      (source_retained_member_in_global A ha hp) s J i.2 ht H
    exact source_single_good_mark_ledger (G c) (ρ c) (C c i.2) i.1.val (X i.1) H'
  have hGood (i) (hi : i∈D) (j) (hj : j∈D) (hij : i≠j)
      (hS' : (i,j)∉Ss) (hB' : (i,j)∉Bs) :
      |d i j-u j*(∑ t∈G c,ρ c t*z t i)-u i*(∑ t∈G c,ρ c t*z t j)+
        (∑ t∈G c,ρ c t)*u i*u j|≤u i*u j := by
    have he : i.1≠j.1 := by
      intro h
      have hv : i.2≠j.2 := fun h' => hij (Prod.ext h h')
      exact hS' (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,h,hv⟩)
    have hB0 : ¬B i.1 j.1 := fun h=>hB' (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,h⟩)
    have hM : ¬mark i j := by
      intro hm
      have hi' := Finset.mem_product.mp (hD hi)
      have hj' := Finset.mem_product.mp (hD hj)
      exact hB0 (source_full_pair_marks_cover_time (G c) (ρ c) (C c) hP hpT b
        i.1 j.1 (hR _ hi'.1) (hR _ hj'.1) he s J i.2 j.2 hi'.2 hj'.2 hm)
    exact source_pair_good_mark_ledger (G c) (ρ c) (C c i.2) (C c j.2)
      i.1.val j.1.val (X i.1) (X j.1) hM
  have hnon (i j : P×ℕ) : 0≤d i j :=
      sourceFiniteJointMass_nonneg _ _ (fun _ _=>ENNReal.toReal_nonneg) _ _ _ _ _ _
  have hdS : ∀ i∈D,∀ j∈D,(i,j)∈Ss ↔ i.1=j.1 ∧ i.2≠j.2 := by
    intro i hi j hj
    simp [Ss,hi,hj]
  have hdB : ∀ i∈D,∀ j∈D,(i,j)∈Bs ↔ B i.1 j.1 := by
    intro i hi j hj
    simp [Bs,hi,hj]
  have hp := multi_residue_moments_weighted (G c) (G c) D (ρ c) z u Ss Bs 1 1
    (fun _ _=>ENNReal.toReal_nonneg) (fun t _ i _=>by unfold z natResidueHit; split <;> simp)
    (fun i _=>by unfold u; positivity) hMass (actual_history_weight_real_subprobability hL m c (G c))
    hs hGood
    ((restricted_pair_debit F D hD Ss (fun i j=>i.1=j.1 ∧ i.2≠j.2) d hnon hdS).trans hSameB)
    ((restricted_pair_debit F D hD Bs (fun i j=>B i.1 j.1) d hnon hdB).trans hCrossB)
  simpa only [add_assoc, show (1:ℝ)+1=2 by norm_num] using hp.2

#print axioms actual_multi_retained_after_second_moment
end
end QuantitativePratt
