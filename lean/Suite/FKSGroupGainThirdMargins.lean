import Suite.FKSGroupGainSectionD
import Suite.FKSStarProbability
import Suite.FKSGroupCapacityImprovement

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The perturbed opening-star capacity LP leaves at least 1/50
marking probability for either actual center rank 3 or rank 4. -/
theorem gain_opening_star_mark_probability (r : ℕ) (hr : r=3 ∨ r=4)
    (s t ω : ℝ) (hω : ω≤1/10^28)
    (h₁ : rankFactor r*s+(3/2)*t≤2*(1+ω))
    (h₂ : rankFactor r*s+(9/2)*t≤(r:ℝ)*(1+ω)) :
    s+t≤49/50 := by
  rcases hr with rfl|rfl <;> norm_num [rankFactor] at h₁ h₂ hω ⊢ <;>
    linarith only [h₁,h₂,hω]

/-- The gain envelope preserves at least 1/4 probability of
avoiding the designated point in the new high matching. -/
theorem gain_opening_path_point_miss (ed : E→Finset V) (H : Finset E) (v : V)
    (x : E→ℝ) (p : Finset E→ℝ) (ω : ℝ)
    (hx : Feasible ed x) (hp : Law ed p) (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (hr : ∀ e∈H,2≤(ed e).card)
    (hTarget : ∀ e∈H,marginal p e≤(1+ω)*edgeMass ed x e) :
    (1:ℝ)/4≤∑ s,if Disjoint s (H.filter (fun e => v∈ed e)) then p s else 0 := by
  classical
  let C := H.filter (fun e => v∈ed e)
  have HC : C⊆Finset.univ.filter (fun e => v∈ed e) :=
    fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  have Hsum : (∑ e∈C,marginal p e)≤(2/3)*(1+ω) := by
    calc
      _ ≤ ∑ e∈C,((1+ω)*(2/3))*x e := by
        apply Finset.sum_le_sum
        intro e he
        have HE := (Finset.mem_filter.mp he).1
        have hM : edgeMass ed x e≤(2/3:ℝ)*x e :=
          mul_le_mul_of_nonneg_right (discount_nonsingleton_le_two_thirds _ (hr e HE)) (hx.1 e)
        exact (hTarget e HE).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hM (by linarith only [hω0]))
      _ = ((1+ω)*(2/3))*(∑ e∈C,x e) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        have HS := (Finset.sum_le_sum_of_subset_of_nonneg HC (fun f _ _ => hx.1 f)).trans (hx.2 v)
        have HH := mul_le_mul_of_nonneg_left HS (show 0≤(1+ω)*(2/3) from by positivity)
        simpa only [mul_one,mul_comm (1+ω)] using HH
  have HM := miss_probability_lower p C hp.1 hp.2.1
  norm_num at hω
  linarith only [HM,Hsum,hω]

/-- Exact perturbed third-matching mark arithmetic. P and P₀ are
combined as one scalar since they enter each bound identically. -/
theorem gain_mark_count_margin (L P P₀ B A₆ J D₀ D₁ : ℝ)
    (hB : B/50≤3*(P+P₀)+2*J+2*D₀+6*D₁)
    (hA : A₆/4≤3*(P+P₀)+4*B+2*D₀+6*D₁)
    (hL : L≤P+P₀+2*B+4*A₆+12*D₁) :
    L≤9949*(P+P₀)+6600*J+6632*D₀+19908*D₁ := by
  linarith only [hB,hA,hL]

#print axioms gain_opening_star_mark_probability
#print axioms gain_opening_path_point_miss
#print axioms gain_mark_count_margin
end
end FKS
