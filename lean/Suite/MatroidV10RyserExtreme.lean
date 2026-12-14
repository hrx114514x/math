import Suite.FKSActiveIncidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V]

/-- Summing the capacities along one edge bounds the total matching load
    plus the extra copies of the chosen edge's weight. -/
theorem intersecting_weight_cap (edge : E → Finset V) (x : E → ℝ)
    (hp : ∀ e, 0 ≤ x e) (hx : ∀ v, rankLoad x (FKS.vertexRow edge v) ≤ 1)
    (hi : ∀ e f, ∃ v, v ∈ edge e ∧ v ∈ edge f) (e : E) :
    (∑ f : E, x f) + ((edge e).card - 1 : ℕ) * x e ≤ (edge e).card := by
  classical
  obtain ⟨v,hv,_⟩ := hi e e
  have hEn : 0 < (edge e).card := Finset.card_pos.mpr ⟨v,hv⟩
  have hOne (f : E) : 1 ≤ ((edge e).filter (fun v => v ∈ edge f)).card :=
    Finset.card_pos.mpr ((hi e f).imp (fun v h => by simpa using h))
  have hDouble : (∑ v ∈ edge e, rankLoad x (FKS.vertexRow edge v)) =
      ∑ f : E, (((edge e).filter fun v => v ∈ edge f).card : ℝ) * x f := by
    simp only [rankLoad,FKS.vertexRow,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hUpper : (∑ v ∈ edge e, rankLoad x (FKS.vertexRow edge v)) ≤ (edge e).card := by
    simpa using Finset.sum_le_sum (s := edge e) (fun v _ => hx v)
  have hLower : (∑ f ∈ Finset.univ.erase e, x f) + (edge e).card * x e ≤
      ∑ f : E, (((edge e).filter fun v => v ∈ edge f).card : ℝ) * x f := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    have he : (edge e).filter (fun v => v ∈ edge e) = edge e :=
      Finset.filter_eq_self.mpr (fun _ h => h)
    rw [he]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro f _
    have hh : (1 : ℝ) ≤ (((edge e).filter fun v => v ∈ edge f).card : ℝ) := by
      exact_mod_cast hOne f
    simpa using mul_le_mul_of_nonneg_right hh (hp f)
  have hS := Finset.sum_erase_add (Finset.univ : Finset E) x (Finset.mem_univ e)
  have hcast : (((edge e).card-1 : ℕ):ℝ) = ((edge e).card:ℝ) - 1 := by
    simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ (edge e).card from hEn))
  rw [hcast]
  rw [hDouble] at hUpper
  linarith

#print axioms intersecting_weight_cap
end
end MatroidBounds
