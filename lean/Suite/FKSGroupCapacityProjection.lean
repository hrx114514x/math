import Suite.FKSCriticalHull

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E U P : Type} [DecidableEq V] [DecidableEq E] [DecidableEq U] [DecidableEq P]
  [Fintype V] [Fintype E] [Fintype U] [Fintype P]

def CapacityMatching (ed : E → Finset V) (cap : V → ℕ) (m : Finset E) : Prop :=
  ∀ v, (m.filter (fun e => v ∈ ed e)).card ≤ cap v

def CapacityLaw (ed : E → Finset V) (cap : V → ℕ) (p : Finset E → ℝ) : Prop :=
  (∀ m, 0 ≤ p m) ∧ (∑ m,p m)=1 ∧ ∀ m, 0 < p m → CapacityMatching ed cap m

def CapacityFeasible (ed : E → Finset V) (cap : V → ℕ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ v,
    (∑ e ∈ Finset.univ.filter (fun e => v ∈ ed e),x e) ≤ (cap v:ℝ)

/-- A finite clone refinement with rank-preserving actual copies of
the original edges. All copies of one edge share a clone, so a matching
can never select two copies of that edge. -/
structure CloneRefinement (ed : E → Finset V) (cap : V → ℕ) (x : E → ℝ)
    (U P : Type) [DecidableEq U] [DecidableEq P] [Fintype U] [Fintype P] where
  vertex : U → V
  origin : P → E
  cloned : P → Finset U
  weight : P → ℝ
  cap_slots : ∀ v, (Finset.univ.filter (fun u => vertex u=v)).card ≤ cap v
  origin_proj : ∀ p, (cloned p).image vertex = ed (origin p)
  origin_rank : ∀ p, (cloned p).card = (ed (origin p)).card
  origin_unsplit : ∀ p q, origin p=origin q → ¬Disjoint (cloned p) (cloned q)
  weight_feasible : Feasible cloned weight
  weight_sum : ∀ e, (∑ p ∈ Finset.univ.filter (fun p => origin p=e),weight p) = x e

variable {ed : E → Finset V} {cap : V → ℕ} {x : E → ℝ}

theorem CloneRefinement.origin_injOn (C : CloneRefinement ed cap x U P) (m : Finset P)
    (hm : Matching C.cloned m) : Set.InjOn C.origin (m : Set P) := by
  intro p hp q hq heq
  by_contra H
  exact C.origin_unsplit p q heq (hm p hp q hq H)

/-- Forgetting the clone labels takes an actual clone matching to one
legal original subfamily. A common clone of same-origin copies is what
makes the vertex counts and no-repeat projection exact. -/
theorem CloneRefinement.project_capacity_matching (C : CloneRefinement ed cap x U P)
    (m : Finset P) (hm : Matching C.cloned m) : CapacityMatching ed cap (m.image C.origin) := by
  classical
  intro v
  let S := m.filter (fun p => v ∈ ed (C.origin p))
  have H : (m.image C.origin).filter (fun e => v ∈ ed e) = S.image C.origin := by
    ext e
    constructor
    · intro he
      obtain ⟨hpe,hpv⟩ := Finset.mem_filter.mp he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hpe
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpv⟩,rfl⟩
    · intro he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hv⟩
  have hit (p : ↥S) : ∃ u ∈ C.cloned p.1, C.vertex u=v := by
    apply Finset.mem_image.mp
    rw [C.origin_proj]
    exact (Finset.mem_filter.mp p.2).2
  let choose (p : ↥S) := (hit p).choose
  have inj : Function.Injective choose := by
    intro p q he
    apply Subtype.ext
    by_cases hn : p.1=q.1
    · exact hn
    · exfalso
      have HD := hm p.1 (Finset.mem_filter.mp p.2).1 q.1 (Finset.mem_filter.mp q.2).1 hn
      have hp : choose p ∈ C.cloned p.1 := (hit p).choose_spec.1
      have hq : choose q ∈ C.cloned q.1 := (hit q).choose_spec.1
      exact Finset.disjoint_left.mp HD hp (he.symm ▸ hq)
  have hsub : ((Finset.univ : Finset ↥S).image choose) ⊆ Finset.univ.filter (fun u => C.vertex u=v) := by
    intro u hu
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hit p).choose_spec.2⟩
  have H' := (Finset.card_le_card hsub).trans (C.cap_slots v)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] at H'
  rw [H,Finset.card_image_of_injOn _]
  · exact H'
  · intro p hp q hq hpq
    exact C.origin_injOn m hm (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq

theorem CloneRefinement.project_marginal (C : CloneRefinement ed cap x U P)
    (p : Finset P → ℝ) (hp : Law C.cloned p) (e : E) :
    marginal (pushWeights (fun m => m.image C.origin) p) e =
      ∑ j ∈ Finset.univ.filter (fun j => C.origin j=e),marginal p j := by
  classical
  rw [pushWeights_marginal]
  let S := Finset.univ.filter (fun j => C.origin j=e)
  simp only [marginal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hz : p m=0
  · simp [hz]
  have hz' : 0 < p m := lt_of_le_of_ne (hp.1 m) (Ne.symm hz)
  have hm := hp.2.2 m hz'
  by_cases H : e ∈ m.image C.origin
  · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp H
    have hS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩
    rw [if_pos H,Finset.sum_eq_single_of_mem j hS,if_pos hj]
    intro k hk hkne
    apply if_neg
    intro hkm
    have hke := (Finset.mem_filter.mp hk).2
    exact hkne (C.origin_injOn m hm hkm hj (hke.trans heq.symm))
  · rw [if_neg H]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply if_neg
    intro hjm
    exact H (Finset.mem_image.mpr ⟨j,hjm,(Finset.mem_filter.mp hj).2⟩)

/-- Given a finite clone refinement, an exact clone-matching law projects
to a normalized nonnegative law on b-matchings with the exact original
rank-discounted marginals. -/
theorem CloneRefinement.project_law (C : CloneRefinement ed cap x U P)
    (p : Finset P → ℝ) (hp : Law C.cloned p)
    (hm : ∀ j, marginal p j = discount (C.cloned j).card * C.weight j) :
    ∃ q : Finset E → ℝ, CapacityLaw ed cap q ∧
      ∀ e, marginal q e = discount (ed e).card*x e := by
  classical
  let sample (m : Finset P) := m.image C.origin
  let q := pushWeights sample p
  have hw : ∀ e, 0 ≤ q e := by
    intro e
    unfold q pushWeights
    apply Finset.sum_nonneg
    intro j _
    split <;> simp [hp.1]
  have hsum : (∑ e, q e) = 1 := by
    unfold q pushWeights
    rw [Finset.sum_comm]
    simp [hp.2.1]
  have hpos : ∀ e, 0 < q e → CapacityMatching ed cap e := by
    intro e he
    by_contra H
    have hz (m : Finset P) : (if e = sample m then p m else (0:ℝ)) = 0 := by
      by_cases heq : e = sample m
      · have hp0 : p m=0 := le_antisymm (le_of_not_gt (fun hp' =>
          H (heq.symm ▸ C.project_capacity_matching m (hp.2.2 m hp')))) (hp.1 m)
        simp [heq,hp0]
      · simp [heq]
    simp [q,pushWeights,eq_comm,hz] at he
  refine ⟨q,⟨hw,hsum,hpos⟩,?_⟩
  intro e
  change marginal (pushWeights (fun m => m.image C.origin) p) e = _
  rw [C.project_marginal p hp e, ← C.weight_sum e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm,C.origin_rank,(Finset.mem_filter.mp hj).2]

/-- The abstract last step of the integer-capacity reduction: construct
actual clone labels and load-splitting data, and only the unit-capacity
theorem is needed to get exact b-matching marginals. -/
theorem CloneRefinement.project_from_unit_FKS (C : CloneRefinement ed cap x U P)
    (unitFKS : GeneralFKS U P) (hE : ∀ e, (ed e).Nonempty) :
    ∃ q : Finset E → ℝ, CapacityLaw ed cap q ∧
      ∀ e, marginal q e = discount (ed e).card*x e := by
  have he (j : P) : (C.cloned j).Nonempty := by
    apply Finset.card_pos.mp
    rw [C.origin_rank]
    exact Finset.card_pos.mpr (hE _)
  obtain ⟨p,hp,hm⟩ := unitFKS C.cloned he C.weight C.weight_feasible
  exact C.project_law p hp hm

#print axioms CloneRefinement.project_capacity_matching
#print axioms CloneRefinement.project_marginal
#print axioms CloneRefinement.project_from_unit_FKS
end
end FKS
