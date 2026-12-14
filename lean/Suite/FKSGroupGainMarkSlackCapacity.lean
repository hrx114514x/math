import Suite.FKSSamplingB6ActualProbability

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem gain_expected_point_demand_capacity (ed : E → Finset V) (x : E → ℝ)
    (p : Finset E → ℝ) (W : Finset V) (δ : ℝ) (hδ : 0 ≤ δ) (hx : Feasible ed x)
    (hp : ∀ e,rankFactor (ed e).card*marginal p e ≤ (1+δ)*x e) :
    (∑ m,p m*∑ e∈m,physicalPointDemand ed W e) ≤ (1+δ)*(W.card:ℝ) := by
  rw [expected_additive_statistic]
  calc
    _  ≤  ∑ e,((W∩ed e).card:ℝ)*((1+δ)*x e) := by
      apply Finset.sum_le_sum
      intro e _
      have H := mul_le_mul_of_nonneg_left (hp e) (Nat.cast_nonneg ((W∩ed e).card))
      convert H using 1 <;> unfold physicalPointDemand <;> ring
    _ = (1+δ)*∑ e,((W∩ed e).card:ℝ)*x e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = (1+δ)*∑ v∈W,MatroidBounds.rankLoad x (vertexRow ed v) := by
      rw [sum_restricted_plane_load]
    _  ≤  _ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith only [hδ])
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
        (Finset.sum_le_sum (s:=W) (f:=fun v=>MatroidBounds.rankLoad x (vertexRow ed v))
          (g:=fun _=>(1:ℝ)) (fun v _=>hx.2 v))

theorem gain_two_event_point_budget (ed : E → Finset V) (x : E → ℝ)
    (p : Finset E → ℝ) (W : Finset V) (δ : ℝ) (hδ : 0 ≤ δ) (hx : Feasible ed x)
    (hp : ∀ e,rankFactor (ed e).card*marginal p e ≤ (1+δ)*x e)
    (hn : ∀ m,0 ≤ p m) (hne : ∀ e,(ed e).Nonempty)
    (A B : Finset E → Prop) [DecidablePred A] [DecidablePred B]
    (hD : ∀ m,A m → ¬B m)
    (c d : ℝ) (hA : ∀ m,A m → c ≤ ∑ e∈m,physicalPointDemand ed W e)
    (hB : ∀ m,B m → d ≤ ∑ e∈m,physicalPointDemand ed W e) :
    c*samplingEventMass p A+d*samplingEventMass p B ≤ (1+δ)*(W.card:ℝ) := by
  unfold samplingEventMass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply le_trans _ (gain_expected_point_demand_capacity ed x p W δ hδ hx hp)
  apply Finset.sum_le_sum
  intro m _
  by_cases HA : A m
  · have HB := hD m HA
    simp only [if_pos HA,if_neg HB,mul_zero,add_zero]
    simpa only [mul_comm c] using mul_le_mul_of_nonneg_left (hA m HA) (hn m)
  · by_cases HB : B m
    · simp only [if_neg HA,if_pos HB,mul_zero,zero_add]
      simpa only [mul_comm d] using mul_le_mul_of_nonneg_left (hB m HB) (hn m)
    · simp only [if_neg HA,if_neg HB,mul_zero,zero_add]
      exact mul_nonneg (hn m) (Finset.sum_nonneg (fun e _=>
        mul_nonneg (Nat.cast_nonneg _) (rankFactor_pos (Finset.card_pos.mpr (hne e))).le))

theorem gain_opening_rank_three {s t δ : ℝ}
    (hδ : δ ≤ 1/1000)
    (h₁ : (7/3)*s+(3/2)*t ≤ 2*(1+δ)) (h₂ : (7/3)*s+(9/2)*t ≤ 3*(1+δ)) :
    s+t ≤ 49/50 := by linarith only [hδ,h₁,h₂]

theorem gain_opening_rank_four {s t δ : ℝ}
    (hδ : δ ≤ 1/1000)
    (h₁ : (13/4)*s+(3/2)*t ≤ 2*(1+δ)) (h₂ : (13/4)*s+(9/2)*t ≤ 4*(1+δ)) :
    s+t ≤ 49/50 := by linarith only [hδ,h₁,h₂]

theorem gain_opening_path_miss_probability (ed : E → Finset V) (x h : E → ℝ)
    (p : Finset E → ℝ) (τ δ : ℝ) (v : V) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/1000)
    (hx : Feasible ed x) (hp : ∀ e,rankFactor (ed e).card*marginal p e ≤ (1+δ)*x e)
    (hn : ∀ m,0 ≤ p m) (hv : (∑ m,p m)=1) (hr : ∀ e,2 ≤ (ed e).card) :
    letI := Classical.decPred (pointUncoveredHigh ed h τ v)
    1/4 ≤ samplingEventMass p (pointUncoveredHigh ed h τ v) := by
  classical
  let W : Finset V := {v}
  let A := pointUncoveredHigh ed h τ v
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have := hr e; omega)
  have hpos (e : E) : 0 ≤ physicalPointDemand ed W e :=
    mul_nonneg (Nat.cast_nonneg _) (rankFactor_pos (by have := hr e; omega)).le
  have hA (m : Finset E) (H : ¬A m) : 3/2 ≤ ∑ e∈m,physicalPointDemand ed W e := by
    unfold A pointUncoveredHigh at H
    push_neg at H
    obtain ⟨j,hj,hVj⟩ := H
    have hj' : j∈m := (Finset.mem_filter.mp hj).1
    have hM : (W∩ed j).Nonempty :=
      ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,hVj⟩⟩
    exact ((rank_factor_at_least_three_halves (hr j)).trans
      (single_cover_has_minimum_point_demand ed W ∅ j _ (by have := hr j; omega) rfl hM)).trans
      (Finset.single_le_sum (fun e _=>hpos e) hj')
  have HC := gain_two_event_point_budget ed x p W δ hδ hx hp hn hne (fun m=>¬A m) (fun _=>False)
     (by simp) (3/2) 0 hA (by simp)
  have HH : (3/2)*samplingEventMass p (fun m=>¬A m) ≤ 1+δ := by simpa [W] using HC
  have HM := sampling_event_complement p hv A
  change 1/4 ≤ samplingEventMass p A
  linarith only [HH,HM,hδ₁]

#print axioms gain_expected_point_demand_capacity
#print axioms gain_opening_path_miss_probability
end
end FKS
