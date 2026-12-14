import Suite.FKSGroupGainPlaneResidualFill

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
attribute [local instance] Classical.propDecidable
variable {I J : Type} [Fintype I] [Fintype J]

/-- Reserve heavy atoms as whole atoms, distribute light atoms over
their available demand, and use the unrestricted atoms to complete
the exact line marginals. -/
theorem gain_plane_allocate_rows (w : I→ℝ) (d : J→ℝ)
    (Heavy Light Free : I→Prop) (Available : I→J→Prop) (pick : I→J)
    (hw : ∀ i,0≤w i) (hd : ∀ j,0≤d j)
    (hH : ∀ i,Heavy i→Available i (pick i))
    (hL : ∀ i,Light i→(1/2:ℝ)≤∑ j,if Available i j then d j else 0)
    (hF : ∀ i,Free i→∀ j,Available i j)
    (hFdis : ∀ i,Free i→¬(Heavy i∨Light i))
    (hHeavy : ∀ j,(∑ i,if Heavy i then w i else 0)≤d j/2)
    (hLight : (∑ i,if Light i then w i else 0)≤1/4)
    (hTotal : (∑ j,d j)≤∑ i,if Heavy i∨Light i∨Free i then w i else 0) :
    ∃ Q : I→J→ℝ,
      (∀ i j,0≤Q i j) ∧ (∀ i,(∑ j,Q i j)≤1) ∧
      (∀ i j,0<Q i j→Available i j) ∧ ∀ j,(∑ i,w i*Q i j)=d j := by
  classical
  let denom (i : I) := ∑ j,if Available i j then d j else 0
  let part (i : I) (j : J) := if Heavy i then (if j=pick i then 1 else 0)
    else if Light i∧Available i j then d j/denom i else 0
  have hDen (i : I) (hi : Light i) : 0<denom i := (by norm_num : (0:ℝ)<1/2).trans_le (hL i hi)
  have hPart (i : I) (j : J) : 0≤part i j := by
    unfold part
    split
    · split <;> norm_num
    · split
      · rename_i H
        exact div_nonneg (hd j) (hDen i H.1).le
      · exact le_rfl
  have hRow (i : I) : (∑ j,part i j)=if Heavy i∨Light i then 1 else 0 := by
    by_cases HH : Heavy i
    · simp [part,HH]
    · by_cases HL : Light i
      · have HE (j : J) : (if Available i j then d j/denom i else 0) =
            (if Available i j then d j else 0)/denom i := by split <;> simp
        simp only [part,HH,HL,false_or,true_and,if_false,if_true,HE,← Finset.sum_div]
        exact div_self (hDen i HL).ne'
      · simp [part,HH,HL]
  have hPartCap (j : J) : (∑ i,w i*part i j)≤d j := by
    have HE (i : I) : w i*part i j≤
        (if Heavy i then w i else 0)+(if Light i then w i else 0)*(2*d j) := by
      by_cases HH : Heavy i
      · have H : part i j≤1 := by simp [part,HH]; split <;> norm_num
        have HL : 0≤(if Light i then w i else 0)*(2*d j) := by
          apply mul_nonneg (by split <;> simp [hw]) (by linarith only [hd j])
        simpa only [HH,if_true] using (mul_le_of_le_one_right (hw i) H).trans (le_add_of_nonneg_right HL)
      · by_cases HL : Light i
        · have H : part i j≤2*d j := by
            simp only [part,HH,HL,if_false,true_and]
            split
            · apply (div_le_iff₀ (hDen i HL)).mpr
              have H := mul_le_mul_of_nonneg_left (hL i HL) (show 0≤2*d j by linarith only [hd j])
              linarith only [H]
            · linarith only [hd j]
          simpa only [HH,HL,if_false,if_true,zero_add] using mul_le_mul_of_nonneg_left H (hw i)
        · simp [part,HH,HL]
    have H := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I))=>HE i)
    rw [Finset.sum_add_distrib,← Finset.sum_mul] at H
    have HL := mul_le_mul_of_nonneg_right hLight (show 0≤2*d j by linarith only [hd j])
    linarith only [H,hHeavy j,HL]
  have hFree (i : I) (H : Free i) (j : J) : part i j=0 := by
    have HH : ¬Heavy i := fun Q=>hFdis i H (Or.inl Q)
    have HL : ¬Light i := fun Q=>hFdis i H (Or.inr Q)
    simp [part,HH,HL]
  have hBudget : (∑ j,d j) ≤ (∑ i,∑ j,w i*part i j)+(∑ i,if Free i then w i else 0) := by
    apply hTotal.trans_eq
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,hRow]
    by_cases HH : Heavy i
    · have HF : ¬Free i := fun H=>hFdis i H (Or.inl HH)
      simp [HH,HF]
    · by_cases HL : Light i
      · have HF : ¬Free i := fun H=>hFdis i H (Or.inr HL)
        simp [HH,HL,HF]
      · by_cases HF : Free i <;> simp [HH,HL,HF]
  obtain ⟨Q,hQ,hQ₁,hQfit,hQE⟩ := gain_plane_residual_fill w d part Free hw hPart
    (fun i=>by rw [hRow]; split <;> norm_num) hFree hPartCap hBudget
  refine ⟨Q,hQ,hQ₁,?_,hQE⟩
  intro i j h
  rcases hQfit i j h with H|H
  · by_cases HH : Heavy i
    · by_cases HJ : j=pick i
      · simpa [HJ] using hH i HH
      · simp [part,HH,HJ] at H
    · by_contra HM
      simp [part,HH,HM] at H
  · exact hF i H j

#print axioms gain_plane_allocate_rows
end
end FKS
