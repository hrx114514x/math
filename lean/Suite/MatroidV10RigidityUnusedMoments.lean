import Suite.MatroidV10RigidityUniform

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [Fintype E]

/-- Exact two incidence moments force an additional edge to coincide
    with a supported line, once the actual plane cover counts have
    produced these moments. -/
theorem rigidity_two_moments_force_line
    (t : E → ℝ) (k : ℝ) (hk : 1 < k)
    (hBounds : ∀ e, 1 ≤ t e ∧ t e ≤ k)
    (hFirst : (∑ e : E,(t e-1)) = k-1)
    (hSecond : (∑ e : E,t e*(t e-1)) = k*(k-1)) :
    (∀ e, t e=1 ∨ t e=k) ∧ ∃ e, t e=k := by
  classical
  let D e := (k-t e)*(t e-1)
  have hD (e : E) : 0 ≤ D e :=
    mul_nonneg (sub_nonneg.mpr (hBounds e).2) (sub_nonneg.mpr (hBounds e).1)
  have hZero : (∑ e : E,D e)=0 := by
    have hEq (e : E) : D e = k*(t e-1)-t e*(t e-1) := by dsimp [D]; ring
    simp_rw [hEq]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hFirst,hSecond,sub_self]
  have hEvery (e : E) : t e=1 ∨ t e=k := by
    have hle := Finset.single_le_sum (f := D) (fun e _ => hD e) (Finset.mem_univ e)
    rw [hZero] at hle
    have h : D e = 0 := le_antisymm hle (hD e)
    change (k-t e)*(t e-1)=0 at h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  refine ⟨hEvery,?_⟩
  apply Classical.byContradiction
  intro hn
  have h1 (e : E) : t e=1 := (hEvery e).resolve_right (fun h => hn ⟨e,h⟩)
  simp [h1] at hFirst
  linarith

#print axioms rigidity_two_moments_force_line
end
end MatroidBounds
