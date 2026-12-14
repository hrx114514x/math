import Suite.PrattV40QuantitativeActualMarkMomentLedger
import Suite.PrattV40QuantitativeActualMultiCountableContinuation
import Suite.PrattV40QuantitativeSamePrimeLedger

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 700000 in
theorem actual_multi_fixed_pivot_from_retained_marks {P L : Finset ℕ}
    (hpL : L ⊆ P) (hP : ∀ p ∈ P,p.Prime) (hL : ∀ p ∈ L,p.Prime)
    (h2L : 2 ∈ L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (R : Finset P) (J s : ℕ) (n eta : ℝ) (hn : 1 < n) (heta : eta ≤ 1/2)
    (hLdef : L = P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n))
    (hR : ∀ p ∈ R,n ≤ (p.val:ℝ)) (hs : s+J ≤ m) :
    let c := restrictFKLState hpL b
    let G := sourceMultiVirtualFinset hL h2L m c n eta s
    let ρ := fun t => (smoothHistoryWeight hL m c t).toReal
    let C (j : ℕ) := sourceActualSolidOffset hL m c j
    let W := (Finset.range J).image (fun j => s+j+1)
    let d (i j : P×ℕ) := sourceFiniteJointMass G ρ (C i.2) (C j.2)
      i.1.val j.1.val (normalizedFKLState b i.1) (normalizedFKLState b j.1)
    let F := R.product W
    letI hz : ∀ p : P, NeZero p.val := fun p => ⟨(hP _ p.property).ne_zero⟩
    let X (p : P) : Fin p.val := ⟨normalizedFKLState b p,(normalizedFKLState_bounds hP b p).2⟩
    let M (i j : P×ℕ) := (X i.1,X j.1) ∈ sourcePairMarkDigits G
      i.1.val j.1.val ρ (C i.2) (C j.2)
    (1/96 ≤ ∑ i ∈ F,(1:ℝ)/i.1.val) → (∑ i ∈ F,(1:ℝ)/i.1.val) ≤ 6 →
    (∀ i ∈ F, X i.1 ∉ sourceSingleMarkDigits G i.1.val ρ (C i.2)) →
    (∑ i ∈ F,∑ j ∈ F, if i.1 = j.1 ∧ i.2 ≠ j.2 then d i j else 0) ≤ 1 →
    (∑ i ∈ F,∑ j ∈ F, if i.1 ≠ j.1 ∧ M i j then d i j else 0) ≤ 1 →
    (∑' t : SmoothHistory P hP m b, if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤ ENNReal.ofReal (1-1/33554432) := by
  intro c G ρ C W d F X M hLo hHi hSingle hSame hCross
  letI hzI : ∀ p : P, NeZero p.val := fun p => ⟨(hP _ p.property).ne_zero⟩
  let Sbad := (F.product F).filter (fun e => e.1.1=e.2.1 ∧ e.1.2≠e.2.2)
  let Cbad := (F.product F).filter (fun e => e.1.1≠e.2.1 ∧ M e.1 e.2)
  have hF (i : P×ℕ) (hi : i ∈ F) : n ≤ (i.1.val:ℝ) ∧ i.2 ≤ m := by
    obtain ⟨hp,ht⟩ := Finset.mem_product.mp hi
    obtain ⟨j,hj,hEq⟩ := Finset.mem_image.mp ht
    have hj' := Finset.mem_range.mp hj
    exact ⟨hR _ hp,by omega⟩
  apply actual_multi_countable_continuation_from_moment_ledgers hpL hP hL h2L m b F Sbad Cbad
    n eta s hn heta hLdef hF hLo hHi
  · intro i hi
    exact source_single_good_mark_ledger G ρ (C i.2) i.1.val (X i.1) (hSingle i hi)
  · intro i hi j hj hne hS hC
    have hp : i.1 ≠ j.1 := by
      intro hp
      have ht : i.2 ≠ j.2 := fun h => hne (Prod.ext hp h)
      exact hS (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hp,ht⟩)
    have hM : ¬M i j := fun hm =>
      hC (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hp,hm⟩)
    exact source_pair_good_mark_ledger G ρ (C i.2) (C j.2) i.1.val j.1.val (X i.1) (X j.1) hM
  · have hEq : (∑ i ∈ F,∑ j ∈ F,if (i,j) ∈ Sbad then d i j else 0) =
        ∑ i ∈ F,∑ j ∈ F,if i.1 = j.1 ∧ i.2 ≠ j.2 then d i j else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp [Sbad,hi,hj]
    change (∑ i ∈ F,∑ j ∈ F,if (i,j) ∈ Sbad then d i j else 0) ≤ 1
    rw [hEq]
    exact hSame
  · have hEq : (∑ i ∈ F,∑ j ∈ F,if (i,j) ∈ Cbad then d i j else 0) =
        ∑ i ∈ F,∑ j ∈ F,if i.1 ≠ j.1 ∧ M i j then d i j else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp [Cbad,hi,hj]
    change (∑ i ∈ F,∑ j ∈ F,if (i,j) ∈ Cbad then d i j else 0) ≤ 1
    rw [hEq]
    exact hCross

#print axioms actual_multi_fixed_pivot_from_retained_marks
end
end QuantitativePratt
