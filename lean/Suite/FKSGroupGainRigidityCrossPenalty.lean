import Suite.FKSGroupGainRigidityRankRatios
import Suite.FKSSamplingNearCliqueGeometry

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem symmetric_disjoint_product_penalty (L H : Finset E) (W : E→E→ℝ)
    (hLH : Disjoint L H) (hW : ∀ a b,0≤W a b) (hsym : ∀ a b,W a b=W b a) :
    (∑ a∈L,∑ b∈H,W a b)≤∑ a,∑ b,W a b/2 := by
  classical
  let A := L ×ˢ H
  let B := H ×ˢ L
  let f (p : E×E) := W p.1 p.2/2
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp hLH (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1
  have hSum := Finset.sum_le_sum_of_subset_of_nonneg (f:=f)
    (Finset.subset_univ (A∪B)) (fun p _ _=>div_nonneg (hW p.1 p.2) (by norm_num))
  rw [Finset.sum_union hAB] at hSum
  change (∑ x∈L ×ˢ H,f x)+(∑ x∈H ×ˢ L,f x)≤∑ x : E×E,f x at hSum
  have hU : (Finset.univ : Finset (E×E))=(Finset.univ : Finset E) ×ˢ (Finset.univ : Finset E) :=
    Finset.univ_product_univ.symm
  rw [hU,Finset.sum_product L H,Finset.sum_product_right H L,Finset.sum_product Finset.univ Finset.univ] at hSum
  have hHalf : (∑ a∈L,∑ b∈H,f (a,b))+(∑ a∈L,∑ b∈H,f (b,a))
      =∑ a∈L,∑ b∈H,W a b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    rw [← hsym a b]
    ring
  rw [hHalf] at hSum
  exact hSum

theorem gain_minimal_rank_cross_penalty (ed : E→Finset V) (x : E→ℝ)
    (k : ℕ) (H : Finset E) (hx : Feasible ed x) (hne : ∀ e,(ed e).Nonempty)
    (hH : ∀ e∈H,k<(ed e).card) :
    let L := minRankSet ed k
    let y := edgeMass ed x
    (∑ e∈L,y e)*(∑ f∈H,rankExcess k (ed f).card*y f)≤gainRigidityRankLoss ed x := by
  classical
  intro L y
  have hD : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro e he hH'
    have hk : (ed e).card=k := (Finset.mem_filter.mp he).2
    exact (Nat.ne_of_gt (hH e hH')) hk
  have hr (e : E) : 1≤(ed e).card := (hne e).card_pos
  have hy (e : E) : 0≤y e := mul_nonneg (sampling_discount_nonneg (hr e)) (hx.1 e)
  let w (a b : E) := rankExcess (ed a).card (ed b).card*y a*y b
  have hW (a b : E) : 0≤w a b :=
    mul_nonneg (mul_nonneg (rankExcess_nonneg (hr a) (hr b)) (hy a)) (hy b)
  have hS (a b : E) : w a b=w b a := by
    have he : rankExcess (ed a).card (ed b).card=rankExcess (ed b).card (ed a).card := by
      unfold rankExcess
      ring
    unfold w
    rw [he]
    ring
  have Hcross := symmetric_disjoint_product_penalty L H w hD hW hS
  calc
    _ = ∑ a∈L,∑ b∈H,w a b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      have hK : (ed a).card=k := (Finset.mem_filter.mp ha).2
      unfold w
      rw [hK]
      ring
    _ ≤ ∑ a,∑ b,w a b/2 := Hcross
    _ = gainRigidityRankLoss ed x := by
      unfold gainRigidityRankLoss
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      unfold w y
      ring

#print axioms symmetric_disjoint_product_penalty
#print axioms gain_minimal_rank_cross_penalty
end
end FKS
