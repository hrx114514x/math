import Suite.MatroidV10RigidityLoads

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E Ω : Type} [Fintype E] [Fintype Ω] [DecidableEq E]

/-- Pressure reversal used in exact_sparse (11). Restrict both ends of an
    ordinary parallel contact to K. The direction of each price inequality
    is reversed using the actual sample marginals and symmetric contacts. -/
theorem sparse_pressure_reverse_exact
    (K : Finset E) (x price : E → ℝ) (contact : E → E → ℝ)
    (hSym : ∀ e f,contact e f=contact f e)
    (S : Ω → Finset E) (μ : Ω → ℝ) (τ : ℝ) (hτ : τ≠0)
    (hMarg : ∀ e,(∑ o ∈ Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ) :
    τ*(∑ o : Ω,μ o*(∑ e ∈ S o∩K,∑ f ∈ K.filter (fun f => price f<price e),
      x f*contact e f)) =
      ∑ f ∈ K,x f*(∑ e ∈ K.filter (fun e => price f<price e),x e*contact f e) := by
  classical
  let L (e : E) := ∑ f ∈ K.filter (fun f => price f<price e),x f*contact e f
  have hSwap : (∑ o : Ω,μ o*(∑ e ∈ S o∩K,L e)) =
      ∑ e ∈ K,(x e/τ)*L e := by
    have hEq (o : Ω) : S o∩K=K.filter (fun e => e∈S o) := by
      ext e
      simp [and_comm]
    simp only [hEq,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter,← Finset.sum_mul,hMarg]
  change τ*(∑ o : Ω,μ o*(∑ e ∈ S o∩K,L e)) = _
  rw [hSwap,Finset.mul_sum]
  have hCancel : (∑ e ∈ K,τ*(x e/τ*L e)) = ∑ e ∈ K,x e*L e := by
    apply Finset.sum_congr rfl
    intro e _
    field_simp [hτ] <;> ring
  rw [hCancel]
  simp only [L,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : price f<price e
  · rw [if_pos h,if_pos h,hSym e f]
    ring
  · simp [h]

#print axioms sparse_pressure_reverse_exact
end
end MatroidBounds
