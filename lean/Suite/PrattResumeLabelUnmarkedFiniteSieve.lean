import Suite.PrattResumeLabelUnmarkedAllowed
import Suite.PrattResumeLabelAbsentAffineResidues
import Suite.PrattResumeLabelVariableResidueSieve

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I : Type*} [Fintype I] [DecidableEq I]

def prattLabelOmittedExtra (C κ U : ℝ) (S T : Finset ℕ) (p : ℕ) : Prop :=
  ∃ i∈S,i∉T ∧ p∈prattLabelBand C κ U i

/-- All true unmarked events are covered by the small set of allowed
bands and counted by the actual variable-root geometric sieve. -/
theorem pratt_label_unmarked_finite_sieve (C κ U : ℝ) (S : Finset ℕ)
    (B : I→Finset ℕ) (K : I→ℕ) (d q N Z k : ℕ) (Aff : ℕ→Prop)
    (Test : ℕ→Prop) [DecidablePred Test]
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (hTest : ∀ x<N,Test x→∀ i p,p∈B i→Aff p→¬p∣d*(q+x)+1) :
    ((∑ x∈Finset.range N,if Test x ∧ (prattLabelOccupied C κ U S (q+x)).card<k then (1:ℤ) else 0 : ℤ):ℝ)≤
      ∑ T∈prattLabelSmallAllowedSets S k,
        ((N:ℝ)*(∏ i,truncatedBandDensity (B i)
          (fun p=>((prattLabelAbsentAndAffineResidues d p (prattLabelOmittedExtra C κ U S T p) (Aff p)).card:ℝ)/(p:ℝ))
          (2*K i))+(Z:ℝ)^2) := by
  classical
  let Q := prattLabelSmallAllowedSets S k
  let F (T : Finset ℕ) (x : ℕ) := Test x ∧ prattLabelAllowedOmissions C κ U S T (q+x)
  have Hx (x : ℕ) :
      (if Test x ∧ (prattLabelOccupied C κ U S (q+x)).card<k then (1:ℤ) else 0)≤
        ∑ T∈Q,if F T x then (1:ℤ) else 0 := by
    by_cases H : Test x ∧ (prattLabelOccupied C κ U S (q+x)).card<k
    · obtain ⟨T,hT,hO⟩ := (pratt_label_unmarked_allowed_iff C κ U S k (q+x)).mp H.2
      rw [if_pos H]
      calc
        _ = (if F T x then (1:ℤ) else 0) := (if_pos (show F T x from ⟨H.1,hO⟩)).symm
        _ ≤ _ := Finset.single_le_sum (f:=fun U=>if F U x then (1:ℤ) else 0) (fun U _=>by dsimp only; split <;> norm_num) hT
    · rw [if_neg H]
      exact Finset.sum_nonneg (fun T _=>by split <;> norm_num)
  have HH : (∑ x∈Finset.range N,if Test x ∧
      (prattLabelOccupied C κ U S (q+x)).card<k then (1:ℤ) else 0) ≤
      ∑ T∈Q,∑ x∈Finset.range N,if F T x then (1:ℤ) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun x _=>Hx x)
  refine (show _≤((∑ T∈Q,∑ x∈Finset.range N,if F T x then (1:ℤ) else 0 : ℤ):ℝ) by
    exact_mod_cast HH).trans ?_
  rw [Int.cast_sum]
  apply Finset.sum_le_sum
  intro T hT
  let E (p : ℕ) := prattLabelAbsentAndAffineResidues d p (prattLabelOmittedExtra C κ U S T p) (Aff p)
  refine pratt_label_variable_residue_sieve B K Z q N E (F T) hP hB hZ ?_
  intro x hx hxTest i p hp
  rw [pratt_label_absent_and_affine_mem d (q+x) p (hP i p hp)]
  rintro (⟨⟨j,hj,hjT,hjp⟩,hD⟩|⟨hAff,hD⟩)
  · exact hxTest.2 j hj hjT p hjp hD
  · exact hTest x hx hxTest.1 i p hp hAff hD

#print axioms pratt_label_unmarked_finite_sieve
end
end Pratt
