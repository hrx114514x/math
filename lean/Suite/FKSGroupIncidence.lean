import Suite.FKSGroupActiveWeights
import Suite.FKSComponentForest

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s : Finset E}

/-- Exactly the two-edge clients of this retained star whose leaf
lies in the union of the given portion of the covering side. -/
def coveredGroupClients (a : BlockerAssignment edges h s) (c : E → Option V)
    (f : E) (center : V) (cover : Finset E) : Finset E :=
  open Classical in Finset.univ.filter fun e =>
    a.partLabel c e = Sum.inl f ∧
      ∃ l ∈ cover.biUnion edges, l ≠ center ∧ edges e = {center,l}

theorem mem_coveredGroupClients (a : BlockerAssignment edges h s) (c : E → Option V)
    (f : E) (center : V) (cover : Finset E) (e : E) :
    e ∈ coveredGroupClients a c f center cover ↔
      a.partLabel c e = Sum.inl f ∧
        ∃ l ∈ cover.biUnion edges, l ≠ center ∧ edges e = {center,l} := by
  simp [coveredGroupClients]

/-- The actual retained label ensures that the low-rank leaf clients
of distinct pivots are disjoint. -/
theorem coveredGroupClients_pairwise
    (a : BlockerAssignment edges h s) (c : E → Option V)
    (pivots side : Finset E) (center : E → V) :
    pivots.toSet.PairwiseDisjoint (fun f => coveredGroupClients a c f (center f) side) := by
  intro f _ g _ hfg
  apply Finset.disjoint_left.mpr
  intro e he hj
  have H := ((mem_coveredGroupClients a c f (center f) side e).mp he).1
  have J := ((mem_coveredGroupClients a c g (center g) side e).mp hj).1
  exact hfg (Sum.inl.inj (H.symm.trans J))

theorem coveredGroupClients_points (a : BlockerAssignment edges h s) (c : E → Option V)
    (f : E) (center : V) (side : Finset E) :
    ∀ e ∈ coveredGroupClients a c f center side, edges e ⊆ insert center (side.biUnion edges) := by
  intro e he
  obtain ⟨_,l,hl,_,hset⟩ := (mem_coveredGroupClients a c f center side e).mp he
  rw [hset]
  intro v hv
  have H : v = center ∨ v = l := by simpa using hv
  rcases H with rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem hl

/-- This is the actual component's low-rank pseudoforest ledger:
the sum of (number of rank≤4 covered leaves minus one) per pivot
is bounded by the points on those covering edges. No separate
partition-disjointness or geometric support hypothesis is needed. -/
theorem actual_component_incidence_budget (a : BlockerAssignment edges h s) (c : E → Option V)
    (pivots side : Finset E) (center : E → V)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (hsize : ∀ f ∈ pivots,
      (coveredGroupClients a c f (center f) (side.filter (fun g => (edges g).card ≤ 4))).Nonempty) :
    (∑ f ∈ pivots, ((coveredGroupClients a c f (center f)
      (side.filter (fun g => (edges g).card ≤ 4))).card - 1)) ≤
    ∑ e ∈ side.filter (fun g => (edges g).card ≤ 4), (edges e).card :=
  component_pseudoforest_budget edges pivots _ center _ hli
    (coveredGroupClients_pairwise a c pivots _ center) hsize
    (fun f _ => coveredGroupClients_points a c f (center f) _)

/-- The pointwise per-star bound from §7 now sums to the actual §8(i)
cover-list bound for these eligible retained groups. -/
theorem actual_component_coverlist_first (a : BlockerAssignment edges h s) (c : E → Option V)
    (pivots side : Finset E) (center : E → V) (rho : E → ℝ)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (hsize : ∀ f ∈ pivots,
      (coveredGroupClients a c f (center f) (side.filter (fun g => (edges g).card ≤ 4))).Nonempty)
    (hcost : ∀ f ∈ pivots, rho f ≤
      (((coveredGroupClients a c f (center f) (side.filter (fun g => (edges g).card ≤ 4))).card:ℝ)-1)/42) :
    (∑ f ∈ pivots, rho f) ≤ (∑ e ∈ side.filter (fun g => (edges g).card ≤ 4), ((edges e).card:ℝ))/42 :=
  component_coverlist_first edges pivots _ center _ rho hli
    (coveredGroupClients_pairwise a c pivots _ center) hsize
    (fun f _ => coveredGroupClients_points a c f (center f) _) hcost

/-- Actual rank-two covering clients satisfy q≤min(2p,p+1). The p+1
branch uses all corresponding incidence columns; the 2p branch
injects leaf clients into the coverers' ground set. -/
theorem actual_two_cover_leaf_count (a : BlockerAssignment edges h s) (c : E → Option V)
    (f : E) (center : V) (twoCover : Finset E)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (hrank : ∀ g ∈ twoCover, (edges g).card = 2)
    (hmiss : ∀ g ∈ twoCover, center ∉ edges g) :
    (coveredGroupClients a c f center twoCover).card ≤ min (2*twoCover.card) (twoCover.card+1) := by
  classical
  let C := coveredGroupClients a c f center twoCover
  have hdisj : Disjoint twoCover C := by
    apply Finset.disjoint_left.mpr
    intro e he hC
    obtain ⟨_,l,_,_,H⟩ := (mem_coveredGroupClients a c f center twoCover e).mp hC
    exact hmiss e he (by simp [H])
  have hp := component_two_cover_leaf_count edges center twoCover C hli hdisj hrank
    (coveredGroupClients_points a c f center twoCover)
  have hchoose (e : E) (he : e ∈ C) :
      ∃ l ∈ twoCover.biUnion edges, l ≠ center ∧ edges e = {center,l} :=
    ((mem_coveredGroupClients a c f center twoCover e).mp he).2
  let leaf (e : E) := if he : e ∈ C then (hchoose e he).choose else center
  have hl (e : E) (he : e ∈ C) :
      leaf e ∈ twoCover.biUnion edges ∧ leaf e ≠ center ∧ edges e = {center,leaf e} := by
    simpa [leaf,he] using (hchoose e he).choose_spec
  have hleaf : Set.InjOn leaf (C : Set E) := by
    intro e he g hg H
    apply hli.injective
    funext v
    have eEq : edges e = edges g := by rw [(hl e he).2.2,(hl g hg).2.2,H]
    simp [incidence,eEq]
  have hs : C.image leaf ⊆ twoCover.biUnion edges := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact (hl e he).1
  have H := (Finset.card_le_card hs).trans (Finset.card_biUnion_le (s := twoCover) (t := edges))
  rw [Finset.card_image_of_injOn hleaf] at H
  have Htwo : ∑ g ∈ twoCover, (edges g).card = 2*twoCover.card := by
    calc
      _ = ∑ _g ∈ twoCover, (2:ℕ) := Finset.sum_congr rfl hrank
      _ = _ := by simp [nsmul_eq_mul,Nat.mul_comm]
  rw [Htwo] at H
  exact le_min H hp

#print axioms actual_component_incidence_budget
#print axioms actual_component_coverlist_first
#print axioms actual_two_cover_leaf_count
end
end FKS
