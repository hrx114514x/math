import Suite.MatroidClosureBudget
import Suite.MatroidTightTrace

namespace MatroidBounds
open scoped BigOperators
noncomputable section
variable {E Ω : Type} [Fintype E] [Fintype Ω] [DecidableEq E]

/-- Exact reversal of the selected endpoint in every oriented price pair:
    the two expected charges are identical because both use x_e x_f / τ. -/
theorem reverse_parallel_charge_identity
    (x : E → ℝ) (μ : Ω → ℝ) (select : Ω → Finset E) (τ : ℝ)
    (P : E → E → Prop) [DecidableRel P]
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) = x e / τ) :
    (∑ o : Ω, μ o * ∑ e : E, ∑ f : E, if P e f ∧ f ∈ select o then x e else 0) =
    (∑ o : Ω, μ o * ∑ e : E, ∑ f : E, if P e f ∧ e ∈ select o then x f else 0) := by
  classical
  have hPair (e f a : E) (w : ℝ) :
      (∑ o : Ω, μ o * (if P e f ∧ a ∈ select o then w else 0)) =
        if P e f then (x a / τ) * w else 0 := by
    by_cases hp : P e f
    · simp only [hp,true_and,if_true]
      rw [← hm a, Finset.sum_mul,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro o _
      by_cases h : a ∈ select o <;> simp [h]
    · simp [hp]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun o e => ∑ f : E, μ o * _)]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun o f => μ o * (if P e f ∧ e ∈ select o then x f else 0))]
  apply Finset.sum_congr rfl
  intro f _
  rw [hPair e f f, hPair e f e]
  split_ifs <;> ring

#print axioms reverse_parallel_charge_identity
end
end MatroidBounds
