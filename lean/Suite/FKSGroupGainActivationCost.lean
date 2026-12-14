import Suite.FKSGroupGainActivationActual

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E J : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq J] [Fintype J]

theorem gainActivationDrop_eq_tags (ed : E→Finset V) (H avoid : Finset E)
    (v : V) (z w : E→ℝ) (hA : avoid⊆H) :
    gainActivationDrop ed H avoid v z w=
      ∑ f∈H,(z f-w f)*((if v∈ed f then (1:ℝ) else 0)+(if f∈avoid then 1 else 0)) := by
  classical
  unfold gainActivationDrop gainCenterHigh
  simp only [mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,← Finset.sum_filter]
  have Hset : H.filter (fun f => f∈avoid)=avoid := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hf => ⟨hA hf,hf⟩⟩
  rw [Hset]

/-- Exact summed loss due to reduced activation probabilities for
the large-star positive excess, bounded by 26 D′. The deterministic
2u/3 premise is the separate clipped-clique lemma. -/
theorem gain_actual_activation_elasticity_cost
    (ed : E→Finset V) (H : Finset E) (p : Finset E→ℝ) (hp : Law ed p)
    (w : E→ℝ) (part clients avoid : J→Finset E) (center : J→V) (G : J→ℝ)
    (hpart : Set.PairwiseDisjoint (Set.univ : Set J) part)
    (hClient : ∀ j,clients j⊆part j) (hAvoid : ∀ j,avoid j⊆part j)
    (hCH : ∀ j,clients j⊆H) (hAH : ∀ j,avoid j⊆H)
    (hCenter : ∀ j e,e∈clients j→center j∈ed e)
    (hw : ∀ e∈H,0≤w e ∧ w e≤marginal p e)
    (hP : ∀ j,(∑ e∈clients j,w e)≤1)
    (hCenterCap : ∀ j,(∑ e∈gainCenterHigh ed H (center j),w e)≤2/3)
    (hP0 : ∀ j,1/39≤1/3-(∑ e∈avoid j,w e))
    (hG : ∀ j,G j≤(2/3)*(∑ e∈clients j,w e)) :
    let P₀ (j : J) := 1/3-(∑ e∈avoid j,w e)
    let P (j : J) := ∑ s,if Disjoint s (gainCenterHigh ed H (center j)∪avoid j) then p s else 0
    (∑ j,(max (G j) 0/P₀ j)*max (P₀ j-P j) 0)≤26*gainClipD ed H (marginal p) w := by
  classical
  dsimp only
  let P₀ (j : J) := 1/3-(∑ e∈avoid j,w e)
  let P (j : J) := ∑ s,if Disjoint s (gainCenterHigh ed H (center j)∪avoid j) then p s else 0
  let drop (j : J) := gainActivationDrop ed H (avoid j) (center j) (marginal p) w
  let u (j : J) := ∑ e∈clients j,w e
  have Hnonneg (j : J) : 0≤drop j := by
    unfold drop gainActivationDrop
    apply add_nonneg
    · exact Finset.sum_nonneg (fun e he => sub_nonneg.mpr (hw e (Finset.mem_filter.mp he).1).2)
    · exact Finset.sum_nonneg (fun e he => sub_nonneg.mpr (hw e (hAH j he)).2)
  have Hdrop (j : J) : max (P₀ j-P j) 0≤drop j := by
    apply max_le _ (Hnonneg j)
    have H := gain_star_activation_clip_lower ed H (avoid j) (center j) p hp w (hCenterCap j)
    change P₀ j-drop j≤P j at H
    linarith only [H]
  have hU (j : J) : 0≤u j := Finset.sum_nonneg (fun e he => (hw e (hCH j he)).1)
  have Hfac (j : J) : max (G j) 0/P₀ j≤26*u j :=
    gain_activation_factor_le_26 _ _ _ (hU j) (hP0 j) (hG j)
  have Hloss : (∑ j,(max (G j) 0/P₀ j)*max (P₀ j-P j) 0)≤
      ∑ j,26*u j*drop j := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul (Hfac j) (Hdrop j) (le_max_right _ _) (mul_nonneg (by norm_num) (hU j))
  have HA := gain_activation_clip_26 ed H (marginal p) w part clients avoid center
    hpart hClient hAvoid hCH hCenter hw hP
  have HT : (∑ j,26*u j*drop j)≤26*gainClipD ed H (marginal p) w := by
    have Htag (j : J) := gainActivationDrop_eq_tags ed H (avoid j) (center j) (marginal p) w (hAH j)
    unfold u drop
    simp_rw [Htag]
    exact HA
  exact Hloss.trans HT

#print axioms gain_actual_activation_elasticity_cost
end
end FKS
