import Suite.FKSGroupGainActivationClip
import Suite.FKSGroupGainCliqueExcess
import Suite.FKSStarProbability
import Suite.FKSGroupCapacityImprovement

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainCenterHigh (ed : E→Finset V) (H : Finset E) (v : V) : Finset E :=
  H.filter (fun e => v∈ed e)

def gainActivationDrop (ed : E→Finset V) (H avoid : Finset E) (v : V) (z w : E→ℝ) : ℝ :=
  (∑ e∈gainCenterHigh ed H v,(z e-w e))+∑ e∈avoid,(z e-w e)

/-- Exact activation lower bound after clipping, from the actual
joint matching law and high center/avoidance incidences. -/
theorem gain_star_activation_clip_lower
    (ed : E→Finset V) (H avoid : Finset E) (v : V)
    (p : Finset E→ℝ) (hp : Law ed p) (w : E→ℝ)
    (hCenter : (∑ e∈gainCenterHigh ed H v,w e)≤2/3) :
    1/3-(∑ e∈avoid,w e)-gainActivationDrop ed H avoid v (marginal p) w≤
      ∑ s,if Disjoint s (gainCenterHigh ed H v∪avoid) then p s else 0 := by
  classical
  let z := marginal p
  let C := gainCenterHigh ed H v
  have hz (e : E) : 0≤z e := by
    unfold z marginal
    exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp.1])
  have Hunion := sum_union_le_nonneg z hz C avoid
  have HP := miss_probability_lower p (C∪avoid) hp.1 hp.2.1
  have HC : (∑ e∈C,z e)=(∑ e∈C,w e)+∑ e∈C,(z e-w e) := by
    rw [Finset.sum_sub_distrib]
    ring
  have HA : (∑ e∈avoid,z e)=(∑ e∈avoid,w e)+∑ e∈avoid,(z e-w e) := by
    rw [Finset.sum_sub_distrib]
    ring
  change 1/3-(∑ e∈avoid,w e)-
    ((∑ e∈C,(z e-w e))+∑ e∈avoid,(z e-w e))≤∑ s,if Disjoint s (C∪avoid) then p s else 0
  exact le_trans (by linarith only [Hunion,HC,HA,hCenter]) HP

theorem gain_high_center_clip_capacity (ed : E→Finset V) (H : Finset E) (v : V)
    (x w : E→ℝ) (hx : Feasible ed x)
    (hr : ∀ e∈H,2≤(ed e).card)
    (hw : ∀ e∈H,w e≤edgeMass ed x e) :
    (∑ e∈gainCenterHigh ed H v,w e)≤2/3 := by
  classical
  let C := gainCenterHigh ed H v
  have HS : C⊆Finset.univ.filter (fun e => v∈ed e) :=
    fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  calc
    _ ≤ ∑ e∈C,(2/3:ℝ)*x e := by
      apply Finset.sum_le_sum
      intro e he
      have hE : e∈H := (Finset.mem_filter.mp he).1
      exact (hw e hE).trans (mul_le_mul_of_nonneg_right
        (discount_nonsingleton_le_two_thirds _ (hr e hE)) (hx.1 e))
    _ = (2/3:ℝ)*(∑ e∈C,x e) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg HS (fun e _ _ => hx.1 e)).trans (hx.2 v))
        (by norm_num : (0:ℝ)≤2/3)

theorem gain_activation_factor_le_26 (u p₀ G : ℝ) (hu : 0≤u)
    (hp : 1/39≤p₀) (hG : G≤(2/3)*u) :
    max G 0/p₀≤26*u := by
  have hp0 : 0<p₀ := lt_of_lt_of_le (by norm_num) hp
  have HC : (2/3:ℝ)*u≤26*u*p₀ := by
    have H := mul_le_mul_of_nonneg_left hp hu
    norm_num at H ⊢
    nlinarith only [H]
  apply (div_le_iff₀ hp0).mpr
  exact max_le (hG.trans HC) (mul_nonneg (mul_nonneg (by norm_num) hu) hp0.le)

#print axioms gain_star_activation_clip_lower
#print axioms gain_activation_factor_le_26
end
end FKS
