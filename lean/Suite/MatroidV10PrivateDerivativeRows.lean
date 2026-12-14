import Suite.MatroidV10PrivateMonomialOverlap
open scoped BigOperators
namespace MatroidBounds
section
variable {R D V : Type} [DecidableEq V]

/-- Sparse dependence counting in the private_slots rounding proof.
A minimal dependence has at most r+1 columns; two moving variables
per column and at least two per touched row leave at most four in any row. -/
theorem private_derivative_rows_four
    (rows : Finset R) (cols : Finset D) (moves : R → ℕ)
    (hMinimal : cols.card≤rows.card+1)
    (hTotal : (∑ i ∈ rows,moves i)≤2*cols.card)
    (hEvery : ∀ i∈rows,2≤moves i) :
    ∀ i∈rows,moves i≤4 := by
  classical
  intro i hi
  have hOther : 2*(rows.erase i).card≤∑ j ∈ rows.erase i,moves j := by
    have h := Finset.sum_le_sum (s := rows.erase i) (f := fun _ => 2)
      (fun j hj => hEvery j (Finset.mem_erase.mp hj).2)
    simpa [Nat.mul_comm] using h
  have hSum := Finset.sum_erase_add rows moves hi
  have hC := Finset.card_erase_of_mem hi
  omega

/-- Disjoint column supports yield the total moving-variable count
needed in the minimal-dependence row budget. -/
theorem private_moving_variable_count
    (cols : Finset D) (supp : D → Finset V)
    (hSize : ∀ d∈cols,(supp d).card≤2) :
    (cols.biUnion supp).card≤2*cols.card := by
  classical
  have hS := rank_load_biUnion_le (fun _ : V => (1:ℝ))
    (fun _ => zero_le_one) cols supp
  have hB := Finset.sum_le_sum (s := cols) (f := fun d => ((supp d).card:ℝ)) (g := fun _ => (2:ℝ))
    (fun d hd => by change ((supp d).card:ℝ)≤2; exact_mod_cast hSize d hd)
  have hC : ((cols.biUnion supp).card:ℝ)≤2*(cols.card:ℝ) := by
    have hS' : ((cols.biUnion supp).card:ℝ)≤∑ d ∈ cols,((supp d).card:ℝ) := by
      simpa [rankLoad] using hS
    simpa [mul_comm] using hS'.trans hB
  exact_mod_cast hC

#print axioms private_derivative_rows_four
#print axioms private_moving_variable_count
end
end MatroidBounds
