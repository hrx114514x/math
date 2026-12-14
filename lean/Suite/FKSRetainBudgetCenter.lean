import Suite.FKSRetainBudgetClassification
import Suite.FKSRetainBudgetSubtype
import Suite.FKSRetainBudgetActivation

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C] [Fintype C]

theorem center_point_mass_bound (ed : E → Finset V) (x : E → ℝ)
    (v : V) (hx : Feasible ed x) (hmin : ∀ e, 2 ≤ (ed e).card) :
    (∑ e ∈ Finset.univ.filter (fun e => v ∈ ed e), edgeMass ed x e) ≤ 2/3 := by
  have D : discount 2 = 2/3 := by norm_num [discount,rankFactor]
  calc
    _ ≤ ∑ e ∈ Finset.univ.filter (fun e => v ∈ ed e), discount 2*x e := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right (star_discount_le (by decide) (hmin e)) (hx.1 e)
    _ = _ * (∑ e ∈ Finset.univ.filter (fun e => v ∈ ed e), x e) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [D]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx.2 v) (by norm_num : (0:ℝ) ≤ 2/3)

theorem ActualStarPartition.avoiding_mass_le (ed : E → Finset V) (x : E → ℝ)
    (s : ActualStarPartition ed) (hx : Feasible ed x)
    (hcl : ∀ e f, (ed e ∩ ed f).Nonempty) :
    (∑ e ∈ s.avoid, edgeMass ed x e) ≤ 4/13 := by
  have has (e : E) (he : e ∈ s.two) : s.leaf e ∈ ed e := by
    rw [← (s.two_form e he).2]
    simp
  have hc (e : E) (he : e ∈ s.two) : s.center ∈ ed e := by
    rw [← (s.two_form e he).2]
    simp
  have hit (e : E) (he : e ∈ s.avoid) (f : E) (hf : f ∈ s.two) : s.leaf f ∈ ed e := by
    obtain ⟨v,hv⟩ := hcl f e
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hv
    rw [← (s.two_form f hf).2] at h1
    rcases (by simpa using h1 : v = s.center ∨ v = s.leaf f) with rfl | rfl
    · exact ((s.high_avoid e he).2 h2).elim
    · exact h2
  have hb := star_leaf_capacity ed x hx s.two s.avoid s.leaf
    (Finset.card_pos.mp (by have H := s.large_enough; omega))
    (Finset.disjoint_left.mpr (fun e he hf => (s.high_avoid e hf).2 (hc e he)))
    (fun e he => ⟨(s.two_form e he).1, has e he⟩) s.leaf_inj
    (fun e he => ⟨(s.high_avoid e he).1, hit e he⟩)
  let k := max 3 s.two.card
  have hk : 4 ≤ k := (s.large_enough).trans (le_max_right _ _)
  have hkpos : (0:ℝ) < s.two.card := by
    exact_mod_cast (by have H := s.large_enough; omega : 0 < s.two.card)
  have hy (e : E) (he : e ∈ s.two) : 0 ≤ edgeMass ed x e := by
    unfold edgeMass
    exact mul_nonneg (star_discount_nonneg (by rw [(s.two_form e he).1]; decide)) (hx.1 e)
  have H0 : 0 ≤ 3*(∑ e ∈ s.two, edgeMass ed x e)/(2*(s.two.card:ℝ)) :=
    div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg hy)) (by positivity)
  have H1 : 1 - 3*(∑ e ∈ s.two, edgeMass ed x e)/(2*(s.two.card:ℝ)) ≤ 1 := by linarith only [H0]
  have H2 := mul_le_mul_of_nonneg_left H1 (star_discount_nonneg (by omega : 1 ≤ k))
  have H3 : discount k ≤ 4/13 := (star_discount_le (by decide : 1 ≤ 4) hk).trans
    (by norm_num [discount,rankFactor])
  exact hb.trans ((H2.trans_eq (mul_one _)).trans H3)

#print axioms center_point_mass_bound
#print axioms ActualStarPartition.avoiding_mass_le
end
end FKS
