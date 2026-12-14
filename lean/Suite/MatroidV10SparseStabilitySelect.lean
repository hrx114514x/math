import Suite.MatroidV10SparseExpectedAccounting
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {Ω : Type} [Fintype Ω]

/-- Deterministic single realization for three stability bounds. This
also handles zero expected bounds, without dividing by zero. -/
theorem sparse_three_stability_bounds_one_realization
    (μ : Ω → ℝ) (hμ : ∀ o,0≤μ o) (hμ₁ : ∑ o : Ω,μ o=1)
    (cost : Fin 3 → Ω → ℝ) (B : Fin 3 → ℝ)
    (hCost : ∀ i o,0≤cost i o) (hB : ∀ i,0≤B i)
    (hMean : ∀ i, (∑ o : Ω, μ o*cost i o)≤B i) :
    ∃ o,0<μ o ∧ ∀ i,cost i o≤4*B i := by
  classical
  let score (i : Fin 3) (o : Ω) := if 0<B i then cost i o/B i else 0
  have hScore (i : Fin 3) (o : Ω) : 0≤score i o := by
    unfold score
    split
    · exact div_nonneg (hCost i o) (hB i)
    · exact le_rfl
  have hMeanScore (i : Fin 3) : (∑ o : Ω,μ o*score i o)≤1 := by
    by_cases hi : 0<B i
    · simp only [score,if_pos hi]
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      exact (div_le_iff₀ hi).mpr (by simpa using hMean i)
    · simp [score,hi]
  have hZero (i : Fin 3) (hi : B i=0) (o : Ω) (ho : 0<μ o) : cost i o=0 := by
    have hOne := Finset.single_le_sum (s := (Finset.univ : Finset Ω))
      (f := fun t => μ t*cost i t) (fun t _ => mul_nonneg (hμ t) (hCost i t)) (Finset.mem_univ o)
    have hh := hOne.trans (hMean i)
    rw [hi] at hh
    apply le_antisymm _ (hCost i o)
    apply le_of_not_gt
    intro hc
    exact (not_lt_of_ge hh) (mul_pos ho hc)
  have hUpper : (∑ o : Ω,μ o*(∑ i : Fin 3,score i o))≤3 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => hMeanScore i)
  have hPick : ∃ o,0<μ o ∧ (∑ i : Fin 3,score i o)<4 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    have hLower : (∑ o : Ω,μ o*4)≤∑ o : Ω,μ o*(∑ i : Fin 3,score i o) := by
      apply Finset.sum_le_sum
      intro o _
      by_cases ho : 0<μ o
      · exact mul_le_mul_of_nonneg_left (h o ho) ho.le
      · have hz : μ o=0 := le_antisymm (le_of_not_gt ho) (hμ o)
        simp [hz]
    rw [← Finset.sum_mul,hμ₁,one_mul] at hLower
    linarith
  obtain ⟨o,ho,hGood⟩ := hPick
  refine ⟨o,ho,fun i => ?_⟩
  by_cases hi : 0<B i
  · have hh : score i o≤∑ j : Fin 3,score j o :=
      Finset.single_le_sum (fun j _ => hScore j o) (Finset.mem_univ i)
    have hl : score i o≤4 := hh.trans hGood.le
    have hl' : cost i o/B i≤4 := by simpa [score,hi] using hl
    exact (div_le_iff₀ hi).mp hl'
  · have hz : B i=0 := le_antisymm (le_of_not_gt hi) (hB i)
    simp [hz,hZero i hz o ho]

#print axioms sparse_three_stability_bounds_one_realization
end
end MatroidBounds
