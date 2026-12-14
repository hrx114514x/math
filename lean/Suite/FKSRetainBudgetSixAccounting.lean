import Suite.FKSRetainBudgetThreeSide

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {P : Type} [DecidableEq P]

def componentBase (i : ℕ) : ℝ := 1/3 + starSurcharge (i:ℝ)
def componentPenaltyNet (i : ℕ) : ℝ := rankPenalty i-componentSideFee i

theorem componentBase_ge (i : ℕ) (h : 2 ≤ i) : 1/3 ≤ componentBase i := by
  have H : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
  have Hp := star_surcharge_nonneg H
  unfold componentBase
  linarith only [Hp]

theorem component_tied_net_saving (i : ℕ) (hi : 2 ≤ i) :
    2/21 ≤ componentPenaltyNet i+componentBase i/((i:ℝ)+1) := by
  by_cases h4 : i ≤ 4
  · interval_cases i <;> norm_num [componentPenaltyNet,componentBase,componentSideFee,rankPenalty,starSurcharge]
  · have H := rank_penalty_high i (by omega)
    have Hp : 0 ≤ componentBase i/((i:ℝ)+1) :=
      div_nonneg (le_trans (by norm_num) (componentBase_ge i hi)) (by positivity)
    unfold componentPenaltyNet
    linarith only [H.1,H.2,Hp]

/-- For six vertices the worst unadjusted gap is 6/21. A single strict
vertex gives at least 1/3 and therefore pays the whole gap. -/
theorem six_vertices_one_strict (vertices : Finset P) (rank : P → ℕ)
    (ordinary : P → ℝ) (ρ : ℝ) (hc : vertices.card = 6)
    (hr : ∀ v ∈ vertices, 2 ≤ rank v)
    (ho : ∀ v ∈ vertices, ordinary v ≤ componentBase (rank v))
    (hρ : ρ ≤ ∑ v ∈ vertices, componentSideFee (rank v))
    (f : P) (hf : f ∈ vertices) (hs : ordinary f ≤ 0) :
    (∑ v ∈ vertices, ordinary v)+ρ ≤ 4 := by
  have pt (v : P) (hv : v ∈ vertices) :
      ordinary v + componentSideFee (rank v) ≤ 2/3+1/21 - (if v=f then 1/3 else 0) := by
    have hg := rank_penalty_gap (rank v) (hr v hv)
    by_cases h : v=f
    · subst v
      rw [if_pos rfl]
      have hb := componentBase_ge (rank f) (hr f hf)
      unfold componentBase rankPenalty at *
      linarith only [hg,hb,hs]
    · rw [if_neg h]
      have H := ho v hv
      unfold componentBase rankPenalty at *
      linarith only [hg,H]
  have H := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at H
  simp [hc,nsmul_eq_mul,hf] at H
  linarith only [hρ,H]

/-- Four vertices on the second side and two tied vertices on the first:
the actual rank-dependent tie discount, rather than only 13/28, pays the
worst gaps on the remaining four vertices. -/
theorem six_vertices_two_ties (vertices : Finset P) (rank : P → ℕ)
    (ordinary : P → ℝ) (ρ : ℝ) (hc : vertices.card = 6)
    (hr : ∀ v ∈ vertices, 2 ≤ rank v)
    (ho : ∀ v ∈ vertices, ordinary v ≤ componentBase (rank v))
    (hρ : ρ ≤ ∑ v ∈ vertices, componentSideFee (rank v))
    (e f : P) (he : e ∈ vertices) (hf : f ∈ vertices) (hne : e ≠ f)
    (ht : ∀ v ∈ ({e,f} : Finset P),
      ordinary v ≤ componentBase (rank v) * ((rank v:ℝ)/((rank v:ℝ)+1))) :
    (∑ v ∈ vertices, ordinary v)+ρ ≤ 4 := by
  have pt (v : P) (hv : v ∈ vertices) :
      ordinary v + componentSideFee (rank v) ≤
        2/3+1/21 - (if v ∈ ({e,f} : Finset P) then 1/7 else 0) := by
    by_cases h : v ∈ ({e,f} : Finset P)
    · rw [if_pos h]
      have H1 := component_tied_net_saving (rank v) (hr v hv)
      have Ho := ht v h
      have Heq : componentBase (rank v)*((rank v:ℝ)/((rank v:ℝ)+1)) =
          componentBase (rank v)-componentBase (rank v)/((rank v:ℝ)+1) := by
        field_simp
        <;> ring
      rw [Heq] at Ho
      unfold componentPenaltyNet componentBase rankPenalty at *
      linarith only [Ho,H1]
    · rw [if_neg h]
      have hg := rank_penalty_gap (rank v) (hr v hv)
      have H := ho v hv
      unfold componentBase rankPenalty at *
      linarith only [hg,H]
  have H := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at H
  have Hsub : ({e,f} : Finset P) ⊆ vertices := by
    intro u hu
    rcases (by simpa using hu : u=e ∨ u=f) with rfl | rfl
    · exact he
    · exact hf
  have Htwo : (∑ v ∈ vertices, if v ∈ ({e,f} : Finset P) then (1:ℝ)/7 else 0) = 2/7 := by
    rw [← Finset.sum_filter]
    have hi : vertices.filter (fun v => v ∈ ({e,f} : Finset P)) = {e,f} := by
      ext v
      exact ⟨fun H' => (Finset.mem_filter.mp H').2,
        fun H' => Finset.mem_filter.mpr ⟨Hsub H',H'⟩⟩
    rw [hi]
    simp [hne]
    norm_num
  rw [Htwo] at H
  simp [hc,nsmul_eq_mul] at H
  linarith only [hρ,H]

/-- §8 sizes four and five, after their structural ordinary and residual
lemmas. The last is the two/three-sided tree with a possible (2,2,3) loss. -/
theorem small_tree_terminal_accounts
    (c₁ c₂ r₁ r₂ : ℝ) (hc₁ : c₁ ≤ 13/14) (hr₁ : r₁ ≤ 1/24) :
    (c₂ ≤ 13/14 → r₂ ≤ 1/24 → c₁+c₂+r₁+r₂ ≤ 2) ∧
    (c₂+r₂ ≤ 2+1/400 → c₁+c₂+r₁+r₂ ≤ 3) := by
  constructor <;> intros <;> linarith

/-- At six vertices with three on each side, the two explicit bad
six-leaf flags cannot coexist (or a checked graph exception eliminates
the only relevant one). The additional ordinary saving, when present,
compensates for even two small deficit terms. -/
theorem six_vertices_three_side_account
    (D₁ D₂ saving : ℝ) (h₁ : -1/400 ≤ D₁) (h₂ : -1/400 ≤ D₂)
    (hs : 0 ≤ saving) (hj : 1/200 ≤ saving ∨
      (0 ≤ D₁ ∧ 0 ≤ D₂) ∨ (1/400 ≤ D₁ ∨ 1/400 ≤ D₂)) :
    0 ≤ D₁+D₂+saving := by
  rcases hj with H | ⟨H,K⟩ | H | H <;> linarith

#print axioms six_vertices_one_strict
#print axioms six_vertices_two_ties
#print axioms small_tree_terminal_accounts
#print axioms six_vertices_three_side_account
end
end FKS
