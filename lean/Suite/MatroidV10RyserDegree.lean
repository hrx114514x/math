import Suite.FKSActiveIncidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V]

theorem sum_edge_degrees (edge : E → Finset V) :
    (∑ v : V, (FKS.vertexRow edge v).card) = ∑ e : E, (edge e).card := by
  classical
  simp only [FKS.vertexRow,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter]
  congr 1
  simp

theorem positive_extreme_rows_cover_all_nonisolated (edge : E → Finset V) (x : E → ℝ)
    (k : ℕ) (hk : 1 < k) (hEdge : ∀ e, (edge e).card = k)
    (hx : RankFeasible (FKS.vertexRow edge) (fun _ => 1) x)
    (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible (FKS.vertexRow edge) (fun _ => 1) y →
      RankFeasible (FKS.vertexRow edge) (fun _ => 1) z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x)
    (hsmall : ∀ e, ((k-1 : ℕ):ℝ) * x e < 1) :
    Fintype.card {v : V // rankLoad x (FKS.vertexRow edge v) = 1} = Fintype.card E ∧
    ∀ v : V, (FKS.vertexRow edge v).Nonempty → rankLoad x (FKS.vertexRow edge v) = 1 := by
  classical
  let row := FKS.vertexRow edge
  let T : Type := {v : V // rankLoad x (row v) = 1}
  let U : Finset V := Finset.univ.filter fun v => rankLoad x (row v) = 1
  let L := traceLinear (fun t : T => row t.val)
  have hLi : Function.Injective L := active_trace_injective row (fun _ => 1) x hx hpos hext
  have hc : Fintype.card E ≤ Fintype.card T := by
    simpa using LinearMap.finrank_le_finrank_of_injective hLi
  have hUC : U.card = Fintype.card T := by simp [U,T,Fintype.card_subtype]
  have hdegree (v : V) (hv : v ∈ U) : k ≤ (row v).card := by
    have htv : rankLoad x (row v) = 1 := (Finset.mem_filter.mp hv).2
    have hvN : (row v).Nonempty := by
      by_contra h
      have hh : row v = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [hh,rankLoad] at htv
    by_contra! hlt
    have hd : ((row v).card : ℝ) ≤ ((k-1 : ℕ):ℝ) := by exact_mod_cast (show (row v).card ≤ k-1 by omega)
    have he e (_ : e ∈ row v) : ((row v).card : ℝ) * x e < 1 :=
      (mul_le_mul_of_nonneg_right hd (hpos e).le).trans_lt (hsmall e)
    have hs : (∑ e ∈ row v, ((row v).card : ℝ) * x e) < ∑ _e ∈ row v, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hvN he
    rw [← Finset.mul_sum] at hs
    change ((row v).card : ℝ) * rankLoad x (row v) < _ at hs
    simpa [htv] using hs
  have hAll : (∑ v : V, (row v).card) = k * Fintype.card E := by
    simp [row,sum_edge_degrees,hEdge,Nat.mul_comm]
  have hTightLower : k * U.card ≤ ∑ v ∈ U, (row v).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := U) (fun v hv => hdegree v hv)
  have hTightUpper : (∑ v ∈ U, (row v).card) ≤ k * Fintype.card E := by
    rw [← hAll]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (by simp)
  have hEq : U.card = Fintype.card E := by
    have hle := Nat.le_of_mul_le_mul_left (hTightLower.trans hTightUpper) (by omega : 0 < k)
    omega
  have hFull : ∑ v ∈ U, (row v).card = k * Fintype.card E := by
    apply Nat.le_antisymm hTightUpper
    rwa [← hEq]
  refine ⟨hUC.symm.trans hEq,?_⟩
  intro v hv
  by_contra! hvn
  have hvU : v ∉ U := fun h => hvn ((Finset.mem_filter.mp h).2)
  have hsd := Finset.sum_sdiff (f := fun v => (row v).card) (Finset.subset_univ U)
  have hsd0 : (∑ v ∈ Finset.univ \ U, (row v).card) = 0 := by
    rw [hAll,hFull] at hsd
    exact Nat.add_right_cancel (hsd.trans (Nat.zero_add _).symm)
  have hv' : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hvU⟩
  have hlt := Finset.single_le_sum (f := fun v => (row v).card)
    (fun a _ => Nat.zero_le _) hv'
  rw [hsd0] at hlt
  exact (Nat.not_lt_of_ge hlt) (Finset.card_pos.mpr hv)

#print axioms sum_edge_degrees
#print axioms positive_extreme_rows_cover_all_nonisolated
end
end MatroidBounds
