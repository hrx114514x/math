import Suite.PrattV40QuantitativeCrossMarks
import Suite.PrattV40QuantitativeMatching

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- At a fixed actual pivot, removing additionally marked later
vertices bounds the whole surviving crossed bad edge set. The earlier
residue assignment is arbitrary and every later degree is tested
against the full earlier group, not only the surviving subfamily. -/
theorem actual_surviving_cross_edge_real_count {A B : Type*}
    (V S : Finset A) (T : Finset B) (hSV : S ⊆ V)
    (bad : A → B → Prop) (r : ℝ)
    (h : ∀ q ∈ T, ((V.filter (fun p => bad p q)).card:ℝ) ≤ r) :
    (((S.product T).filter (fun e => bad e.1 e.2)).card:ℝ) ≤ T.card*r := by
  have he : (∑ q ∈ T, (S.filter (fun p => bad p q)).card) =
      ((S.product T).filter (fun e => bad e.1 e.2)).card := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    have H (q : B) : (S.filter (fun p => bad p q)).card =
        ∑ p ∈ S, if bad p q then (1:ℕ) else 0 := by
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    simp_rw [H]
    rw [Finset.sum_comm (s := T) (t := S)]
    exact (Finset.sum_product' S T (fun p q => if bad p q then (1:ℕ) else 0)).symm
  have hc : (((S.product T).filter (fun e => bad e.1 e.2)).card:ℝ) =
      ∑ q ∈ T, ((S.filter (fun p => bad p q)).card:ℝ) := by exact_mod_cast he.symm
  rw [hc]
  apply (Finset.sum_le_sum (fun q hq =>
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hSV))).trans (h q hq))).trans
  simp [nsmul_eq_mul]

#print axioms actual_surviving_cross_edge_real_count
end
end QuantitativePratt
