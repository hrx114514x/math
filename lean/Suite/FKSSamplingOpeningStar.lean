import Suite.FKSSamplingPlaneSlack
import Suite.FKSExpectation
import Suite.SamplingPriceConstants

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def physicalPointDemand (ed : E→Finset V) (W : Finset V) (e : E) : ℝ :=
  ((W∩ed e).card:ℝ)*rankFactor (ed e).card

theorem expected_point_demand_capacity (ed : E→Finset V) (x : E→ℝ)
    (p : Finset E→ℝ) (W : Finset V) (hx : Feasible ed x)
    (hp : ∀ e, rankFactor (ed e).card * marginal p e≤x e) :
    (∑ m,p m*∑ e∈m,physicalPointDemand ed W e)≤(W.card:ℝ) := by
  rw [expected_additive_statistic]
  calc
    _ ≤ ∑ e,((W∩ed e).card:ℝ)*x e := by
      apply Finset.sum_le_sum
      intro e _
      have H := mul_le_mul_of_nonneg_left (hp e) (Nat.cast_nonneg ((W∩ed e).card))
      convert H using 1 <;> unfold physicalPointDemand <;> ring
    _ = ∑ v∈W,MatroidBounds.rankLoad x (vertexRow ed v) :=
      (sum_restricted_plane_load ed x W).symm
    _ ≤ ∑ _v∈W,(1:ℝ) := Finset.sum_le_sum (fun v _ => hx.2 v)
    _ = _ := by simp

def samplingEventMass (p : Finset E→ℝ) (Event : Finset E→Prop) [DecidablePred Event] : ℝ :=
  ∑ m,if Event m then p m else 0

theorem two_event_point_budget (ed : E→Finset V) (x : E→ℝ)
    (p : Finset E→ℝ) (W : Finset V) (hx : Feasible ed x)
    (hp : ∀ e,rankFactor (ed e).card * marginal p e≤x e)
    (hn : ∀ m,0≤p m) (hne : ∀ e,(ed e).Nonempty)
    (A B : Finset E→Prop) [DecidablePred A] [DecidablePred B]
    (hD : ∀ m,A m→¬ B m)
    (c d : ℝ) (hA : ∀ m,A m→c≤∑ e∈m,physicalPointDemand ed W e)
    (hB : ∀ m,B m→d≤∑ e∈m,physicalPointDemand ed W e) :
    c*samplingEventMass p A+d*samplingEventMass p B≤(W.card:ℝ) := by
  unfold samplingEventMass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply le_trans _ (expected_point_demand_capacity ed x p W hx hp)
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
      refine mul_nonneg (hn m) (Finset.sum_nonneg (fun e _ => ?_))
      exact mul_nonneg (Nat.cast_nonneg _) (rankFactor_pos (Finset.card_pos.mpr (hne e))).le

theorem single_cover_has_minimum_point_demand (ed : E→Finset V)
    (W m : Finset V) (j : E) (k : ℕ) (hk : 1≤k)
    (hRank : (ed j).card=k) (hMeet : (W∩ed j).Nonempty) :
    rankFactor k≤physicalPointDemand ed W j := by
  have HC : (1:ℝ)≤(W∩ed j).card := by exact_mod_cast Finset.card_pos.mpr hMeet
  unfold physicalPointDemand
  rw [hRank]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right HC (rankFactor_pos hk).le

/-- Actual vertex-capacity incidence supplies both linear inequalities
    in the opening-star estimate; the events may depend on the whole
    third matching, not independent coins. -/
theorem opening_star_probability_bound (ed : E→Finset V) (x : E→ℝ)
    (p : Finset E→ℝ) (W L : Finset V) (k : ℕ) (hk : k=3∨k=4)
    (hW : W.card=k) (hL : L.card=2) (hx : Feasible ed x)
    (hp : ∀ e,rankFactor (ed e).card * marginal p e≤x e)
    (hn : ∀ m,0≤p m) (hne : ∀ e,(ed e).Nonempty)
    (A B : Finset E→Prop) [DecidablePred A] [DecidablePred B]
    (hD : ∀ m,A m→¬B m)
    (hSingle : ∀ m,A m→∃ j∈m,(ed j).card=k ∧ (W∩ed j).Nonempty ∧ (L∩ed j).Nonempty)
    (hThree : ∀ m,B m→∃ T⊆m,T.card=3 ∧
      (∀ j∈T,(ed j).card=2 ∧ (W∩ed j).Nonempty) ∧
      ∃ j∈m,(ed j).card=2 ∧ (L∩ed j).Nonempty) :
    samplingEventMass p A+samplingEventMass p B≤41/42 := by
  classical
  have hk0 : 1≤k := by rcases hk with rfl|rfl <;> decide
  have hPos (Q : Finset V) (e : E) : 0≤physicalPointDemand ed Q e :=
    mul_nonneg (Nat.cast_nonneg _) (rankFactor_pos (Finset.card_pos.mpr (hne e))).le
  have HS (Q : Finset V) (m : Finset E) (j : E) (Hj : j∈m)
      (r : ℕ) (hr : 1≤r) (hJ : (ed j).card=r) (hQ : (Q∩ed j).Nonempty) :
      rankFactor r≤∑ e∈m,physicalPointDemand ed Q e :=
    (single_cover_has_minimum_point_demand ed Q ∅ j r hr hJ hQ).trans
      (Finset.single_le_sum (fun e _ => hPos Q e) Hj)
  have hA (m : Finset E) (ha : A m) : rankFactor k≤∑ e∈m,physicalPointDemand ed L e := by
    obtain ⟨j,hj,hJ,_,hL'⟩ := hSingle m ha
    exact HS L m j hj k hk0 hJ hL'
  have hB (m : Finset E) (hb : B m) : rankFactor 2≤∑ e∈m,physicalPointDemand ed L e := by
    obtain ⟨_,_,_,_,j,hj,hJ,hL'⟩ := hThree m hb
    exact HS L m j hj 2 (by decide) hJ hL'
  have hA' (m : Finset E) (ha : A m) : rankFactor k≤∑ e∈m,physicalPointDemand ed W e := by
    obtain ⟨j,hj,hJ,hW',_⟩ := hSingle m ha
    exact HS W m j hj k hk0 hJ hW'
  have hB' (m : Finset E) (hb : B m) : 3*rankFactor 2≤∑ e∈m,physicalPointDemand ed W e := by
    obtain ⟨T,hTm,hT,hEach,_⟩ := hThree m hb
    calc
      _ = ∑ _e∈T,rankFactor 2 := by simp [nsmul_eq_mul,hT]
      _ ≤ ∑ e∈T,physicalPointDemand ed W e := Finset.sum_le_sum fun e he =>
        single_cover_has_minimum_point_demand ed W ∅ e 2 (by decide) (hEach e he).1 (hEach e he).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTm (fun e _ _ => hPos W e)
  have HB := two_event_point_budget ed x p L hx hp hn hne A B hD _ _ hA hB
  have HC := two_event_point_budget ed x p W hx hp hn hne A B hD _ _ hA' hB'
  rw [hL] at HB
  rw [hW] at HC
  rcases hk with rfl|rfl <;> norm_num [rankFactor] at HB HC
  · exact LeanSuite.SamplingProgress.opening_rank_three (by linarith only [HB]) (by linarith only [HC])
  · exact (LeanSuite.SamplingProgress.opening_rank_four (by linarith only [HB]) (by linarith only [HC])).trans (by norm_num)

#print axioms opening_star_probability_bound
end
end FKS
