import Suite.MatroidV10RigidityLoads

namespace MatroidBounds
open scoped BigOperators
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Each small label costs at least 1/4 of the variance, so its cardinality
    and total mass are bounded by the same variance term. -/
theorem rigidity_small_count_and_mass
    (x : E → ℝ) (k : ℝ) (hk : 0<k) (A : Finset E)
    (hS : ∀ e∈A, x e≤1/(2*k)) :
    let V := ∑ e : E,(k*x e-1)^2
    (A.card : ℝ) ≤ 4*V ∧ rankLoad x A ≤ 2*V/k := by
  classical
  dsimp
  have hOne (e : E) (he : e∈A) : (1/4:ℝ) ≤ (k*x e-1)^2 := by
    have hh := (le_div_iff₀ (show 0<2*k by positivity)).mp (hS e he)
    have h0 : 0 ≤ (1/2:ℝ)-k*x e := by nlinarith only [hh]
    nlinarith only [h0,sq_nonneg ((1/2:ℝ)-k*x e)]
  have hSum := (Finset.sum_le_sum (s := A) hOne).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun e _ _ => sq_nonneg (k*x e-1)))
  simp only [Finset.sum_const,nsmul_eq_mul] at hSum
  refine ⟨by linarith only [hSum],?_⟩
  have hMass := Finset.sum_le_sum (s := A) hS
  simp only [Finset.sum_const,nsmul_eq_mul] at hMass
  change rankLoad x A ≤ _ at hMass
  have hTimes := mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ 4*(∑ e : E,(k*x e-1)^2) by
    linarith only [hSum]) (show 0≤1/(2*k) by positivity)
  exact hMass.trans (hTimes.trans_eq (by ring))

#print axioms rigidity_small_count_and_mass
end
end MatroidBounds
