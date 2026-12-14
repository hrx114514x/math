import Suite.MatroidV10RyserDegree

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V C : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] [DecidableEq C]

theorem rigidity_row_loads_per_color (edge : E → Finset V) (col : V → C)
    (hColor : ∀ (e : E) (c : C), ∃! v, v ∈ edge e ∧ col v = c)
    (x : E → ℝ) (c : C) :
    (∑ v ∈ Finset.univ.filter (fun v => col v=c), rankLoad x (FKS.vertexRow edge v)) =
      ∑ e : E, x e := by
  classical
  let A : Finset V := Finset.univ.filter (fun v => col v=c)
  have hRow (v : V) : rankLoad x (FKS.vertexRow edge v) = ∑ e : E, if v ∈ edge e then x e else 0 := by
    unfold rankLoad FKS.vertexRow
    rw [Finset.sum_filter]
  change (∑ v ∈ A, rankLoad x (FKS.vertexRow edge v)) = _
  simp_rw [hRow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨v,hv,hUni⟩ := hColor e c
  have hva : v∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.2⟩
  rw [Finset.sum_eq_single_of_mem v hva]
  · simp [hv.1]
  · intro b hb hne
    have hcc := (Finset.mem_filter.mp hb).2
    have hnot : b ∉ edge e := fun h => hne (hUni b ⟨h,hcc⟩)
    simp [hnot]

theorem rigidity_total_row_loads (edge : E → Finset V) (x : E → ℝ) (k : ℕ)
    (hEdge : ∀ e, (edge e).card=k) :
    (∑ v : V, rankLoad x (FKS.vertexRow edge v)) = (k : ℝ)*(∑ e : E,x e) := by
  classical
  simp only [rankLoad,FKS.vertexRow,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter,Finset.filter_univ_mem,Finset.sum_const,nsmul_eq_mul,hEdge]

theorem tight_degrees_under_coordinate_cap (edge : E → Finset V) (x : E → ℝ)
    (d : ℕ) (η : ℝ) (hd : 2 ≤ d) (hη : 0 ≤ η)
    (hSmall : η < 1 / ((d:ℝ)-1)) (hcap : ∀ e, (d:ℝ)*x e ≤ 1+η)
    (v : V) (ht : rankLoad x (FKS.vertexRow edge v) = 1) :
    d ≤ (FKS.vertexRow edge v).card := by
  classical
  let A := FKS.vertexRow edge v
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by linarith
  apply le_of_not_gt
  intro h
  have hsmallc : (A.card : ℝ) ≤ (d:ℝ)-1 := by
    have h0 : A.card+1 ≤ d := h
    have hh : (A.card : ℝ)+1 ≤ (d:ℝ) := by exact_mod_cast h0
    linarith
  have hsum : (d:ℝ)*rankLoad x A ≤ (A.card:ℝ)*(1+η) := by
    unfold rankLoad
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := A) (fun e _ => hcap e)
  have hprod : η*((d:ℝ)-1) < 1 :=
    (lt_div_iff₀ (by linarith : 0 < (d:ℝ)-1)).mp hSmall
  have hcontr := le_trans hsum (mul_le_mul_of_nonneg_right hsmallc (by linarith : 0≤1+η))
  change rankLoad x A = 1 at ht
  rw [ht] at hcontr
  nlinarith only [hcontr,hprod]

#print axioms rigidity_row_loads_per_color
#print axioms rigidity_total_row_loads
#print axioms tight_degrees_under_coordinate_cap
end
end MatroidBounds
