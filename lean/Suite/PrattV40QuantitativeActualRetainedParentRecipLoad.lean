import Suite.PrattV40QuantitativeRetainedParentGroupsFacts
import Suite.PrattV40QuantitativeMultiParentReciprocalLoad
import Suite.PrattV40QuantitativeActualTargetGroupBudgets

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_actual_retained_parent_reciprocal_load {P L : Finset ℕ}
    {hP : ∀ p ∈ P,p.Prime} {hLP : L ⊆ P} {n k : ℕ} {hn : 0 < n}
    {Q : Finset ℕ} {hQ : Q ⊆ Finset.range k}
    {hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P} {b : Pratt.PrattFKLState P}
    {U : Pratt.PrattFKLState L → ∀ p : sourceTargetPrimeUnion n k,Finset (Fin p.val)}
    {M : Pratt.PrattFKLState L → ∀ e : orderedDistinctPrimeGrid (sourceTargetPrimeUnion n k),
      Finset (Fin e.val.1 × Fin e.val.2)}
    (A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M) (J s : ℕ)
    (hv : 0 < Real.log n) (hk : k ≤ 2*Q.card)
    (hJlo : Real.log n/2 ≤ (J:ℝ)*k) (hJhi : (J:ℝ)*k ≤ 3*Real.log n)
    (hTCard : ∀ i ∈ Q, let T := sourceTargetPrimeInterval n i
      (((1000:ℕ)^i*n:ℕ):ℝ) ≤ 3*Real.log n*T.card ∧
        (T.card:ℝ)*Real.log n ≤ 2*(((1000:ℕ)^i*n:ℕ):ℝ)) :
    let R := Q.biUnion (sourceRetainedParentGroups A)
    let W := (Finset.range J).image (fun j => s+j+1)
    let F := R.product W
    1/96 ≤ (∑ i ∈ F,(1:ℝ)/i.1.val) ∧ (∑ i ∈ F,(1:ℝ)/i.1.val) ≤ 6 := by
  intro R W F
  let S := sourceRetainedParentGroups A
  let scale (i : ℕ) : ℝ := (((1000:ℕ)^i*n:ℕ):ℝ)
  let N (i : ℕ) : ℕ := (sourceTargetPrimeInterval n i).card
  have hN (i) (hi : i ∈ Q) : 0 < scale i ∧
      scale i ≤ 3*Real.log n*N i ∧ (N i:ℝ)*Real.log n ≤ 2*scale i :=
    ⟨by dsimp only [scale]; positivity,(hTCard i hi).1,(hTCard i hi).2⟩
  have hS (i) (hi : i ∈ Q) : N i ≤ 3*(S i).card ∧ (S i).card ≤ N i := by
    have H := source_retained_parent_groups_card A i hi
    exact ⟨by dsimp only [S,N]; omega,H.2⟩
  have hPr (i) (hi : i ∈ Q) (p : P) (hp : p ∈ S i) :
      scale i ≤ p.val ∧ (p.val:ℝ) ≤ 2*scale i := by
    have H := mem_sourceTargetPrimeInterval.mp (source_retained_parent_groups_subset A i hi p hp)
    exact ⟨by dsimp only [scale]; exact_mod_cast H.2.1.le,
      by dsimp only [scale]; exact_mod_cast H.2.2⟩
  have hk' := (Finset.card_le_card hQ).trans_eq (Finset.card_range _)
  have H := multi_retained_parent_reciprocal_load Q S (fun p => (p.val:ℝ)) N scale
    k J (Real.log n) hv hk hk' hJlo hJhi hN hS hPr
  have hw : W.card = J := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),Finset.card_range]
  have hr : (∑ p ∈ R,(1:ℝ)/p.val) = ∑ i ∈ Q,∑ p ∈ S i,(1:ℝ)/p.val :=
    Finset.sum_biUnion (source_retained_parent_group_disjoint n k hn Q hQ S
      (fun i hi p hp => source_retained_parent_groups_subset A i hi p hp))
  have hF : (∑ i ∈ F,(1:ℝ)/i.1.val) =
      (J:ℝ)*(∑ i ∈ Q,∑ p ∈ S i,(1:ℝ)/p.val) := by
    have he := Finset.sum_product' R W (fun (p : P) (_ : ℕ) => (1:ℝ)/p.val)
    calc
      _ = ∑ p ∈ R,∑ _ ∈ W,(1:ℝ)/p.val := he
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,hw,← Finset.mul_sum,hr]
  rw [hF]
  exact H

#print axioms source_actual_retained_parent_reciprocal_load
end
end QuantitativePratt
