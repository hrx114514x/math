import Suite.FKSStarCost

namespace FKS
open scoped BigOperators
noncomputable section

/-- The original ordinary tied-cost cap, including every rank beyond the
finite list in the manuscript. -/
theorem tied_cost_at_most (i : ℕ) (hi : 2 ≤ i) :
    (1/3+starSurcharge (i:ℝ))*((i:ℝ)/((i:ℝ)+1)) ≤ 13/28 := by
  by_cases h : i ≤ 7
  · interval_cases i <;> norm_num [starSurcharge]
  · have h8 : (8:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 8 ≤ i by omega)
    have H := star_surcharge_anti (by norm_num : (2:ℝ) ≤ 8) h8
    have hsi := star_surcharge_nonneg (t := (i:ℝ)) (by linarith)
    have hfrac : (i:ℝ)/((i:ℝ)+1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    calc
      _ ≤ (1/3+starSurcharge (i:ℝ))*1 := mul_le_mul_of_nonneg_left hfrac (by linarith)
      _ ≤ 1/3+starSurcharge 8 := by linarith only [H]
      _ ≤ _ := by norm_num [starSurcharge]

/-- Section 8(i)'s integer-sensitive conversion from a large-star per-star
charge to a linear budget in the number of used low-rank leaves. -/
theorem large_star_charge_per_leaf (m : ℕ) (hm : 5 ≤ m) :
    ((m : ℝ)-4)/(3*(m:ℝ)) ≤ ((m:ℝ)-1)/42 := by
  have H : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_iff₀ (by linarith)).mpr
  have h : (0:ℝ) ≤ ((m:ℝ)-7)*((m:ℝ)-8) := by
    by_cases ht : m ≤ 7
    · have hh : (m:ℝ) ≤ 7 := by exact_mod_cast ht
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hh : 8 ≤ (m:ℝ) := by exact_mod_cast (show 8 ≤ m by omega)
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith only [h]

/-- Comparison for cycles and the large-tree branch of Section 8. The
inputs are precisely the cardinality and saving inequalities of those
branches; no assumption about a bipartite graph representation is used. -/
theorem large_component_budget (cost : ℝ) (n d : ℕ)
    (h :
      (n ≤ d ∧ cost ≤ (n:ℝ)) ∨
      (7 ≤ n ∧ n = d+1 ∧ cost ≤ (5/7)*(n:ℝ))) :
    cost ≤ 2*(d:ℝ)-(n:ℝ) := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2,h3⟩
  · have hh : (n:ℝ) ≤ (d:ℝ) := by exact_mod_cast h1
    linarith only [hh,h2]
  · have hh : (7:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1
    have hh' : (n:ℝ) = (d:ℝ)+1 := by exact_mod_cast h2
    linarith only [hh,hh',h3]

#print axioms tied_cost_at_most
#print axioms large_star_charge_per_leaf
#print axioms large_component_budget
end
end FKS
