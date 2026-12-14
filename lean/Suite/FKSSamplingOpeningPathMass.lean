import Suite.FKSSamplingOpeningStar
import Suite.FKSSamplingPriceCuts

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def pointUncoveredHigh (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (v : V) (m : Finset E) : Prop :=
  ∀ e∈priceHigh h τ m,v∉ed e

theorem sampling_event_complement (p : Finset E→ℝ) (h : (∑ m,p m)=1)
    (A : Finset E→Prop) [DecidablePred A] :
    samplingEventMass p A+samplingEventMass p (fun m=>¬A m)=1 := by
  unfold samplingEventMass
  rw [← Finset.sum_add_distrib,← h]
  apply Finset.sum_congr rfl
  intro m _
  by_cases H : A m <;> simp [H]

theorem rank_factor_at_least_three_halves {k : ℕ} (hk : 2≤k) :
    3/2≤rankFactor k := by
  by_cases H : k=2
  · subst k; norm_num [rankFactor]
  · have hK : (3:ℝ)≤(k:ℝ) := by exact_mod_cast (show 3≤k by omega)
    have hP : (0:ℝ)<(k:ℝ) := by linarith only [hK]
    unfold rankFactor
    linarith only [hK, div_nonneg (show (0:ℝ)≤1 by norm_num) hP.le]

/-- The opening event in B6 is an actual event of the third high
matching, and has probability at least one third. -/
theorem opening_path_miss_probability (ed : E→Finset V) (x h : E→ℝ)
    (p : Finset E→ℝ) (τ : ℝ) (v : V)
    (hx : Feasible ed x) (hp : ∀ e,rankFactor (ed e).card * marginal p e≤x e)
    (hn : ∀ m,0≤p m) (ht : (∑ m,p m)=1)
    (hr : ∀ e,2≤(ed e).card) :
    letI := Classical.decPred (pointUncoveredHigh ed h τ v)
    1/3≤samplingEventMass p (pointUncoveredHigh ed h τ v) := by
  classical
  let W : Finset V := {v}
  let A := pointUncoveredHigh ed h τ v
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have := hr e; omega)
  have hpos (e : E) : 0≤physicalPointDemand ed W e :=
    mul_nonneg (Nat.cast_nonneg _) (rankFactor_pos (by have := hr e; omega)).le
  have hA (m : Finset E) (H : ¬ A m) :
      3/2≤∑ e∈m,physicalPointDemand ed W e := by
    unfold A pointUncoveredHigh at H
    push_neg at H
    obtain ⟨j,hj,hvj⟩ := H
    have hj' : j∈m := (Finset.mem_filter.mp hj).1
    have hM : (W∩ed j).Nonempty :=
      ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,hvj⟩⟩
    exact ((rank_factor_at_least_three_halves (hr j)).trans
      (single_cover_has_minimum_point_demand ed W ∅ j _ (by have := hr j; omega) rfl hM)).trans
      (Finset.single_le_sum (fun e _ => hpos e) hj')
  have HC := two_event_point_budget ed x p W hx hp hn hne (fun m=>¬ A m) (fun _=>False)
    (by simp) (3/2) 0 hA (by simp)
  have HH : (3/2)*samplingEventMass p (fun m=>¬A m)≤1 := by simpa [W] using HC
  have HM := sampling_event_complement p ht A
  show 1/3≤samplingEventMass p A
  linarith only [HH,HM]

#print axioms opening_path_miss_probability
end
end FKS
