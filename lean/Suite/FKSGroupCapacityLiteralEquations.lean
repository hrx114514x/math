import Suite.FKSGroupCapacityMinimalFace

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_tight_singletons_no_outside (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hx : CapacityFeasible ed b x) (hPos : ∀ e,0<x e)
    (v : V) (S : Finset E) (hEd : ∀ e∈S,ed e={v})
    (hT : (∑ e∈S,x e)=(b v:ℝ))
    (e : E) (he : v∈ed e) : e∈S := by
  classical
  by_contra h
  have hSub : insert e S⊆incidentEdges ed v := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hEd f hf]⟩
  have H := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun f _ _ => (hx.1 f).1)).trans
    (show (∑ f∈incidentEdges ed v,x f)≤(b v:ℝ) from hx.2 v)
  rw [Finset.sum_insert h,hT] at H
  exact (not_le_of_gt (lt_add_of_pos_left _ (hPos e))) H

theorem capacity_tight_singletons_group (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hx : CapacityFeasible ed b x) (hPos : ∀ e,0<x e)
    (v : V) (hT : (∑ e∈singletonLabels ed v,x e)=(b v:ℝ)) :
    IsCapacitySingletonGroup ed b x (fun _ => 0) (singletonLabels ed v) := by
  classical
  have he (f : E) (hf : f∈singletonLabels ed v) : ed f={v} := (Finset.mem_filter.mp hf).2
  refine ⟨v,he,hT,?_,fun _ _ _ _ => rfl⟩
  intro f hf g hg
  apply Finset.disjoint_left.mpr
  intro u hu huv
  have H : u=v := by simpa [he f hf] using hu
  subst u
  exact hg (capacity_tight_singletons_no_outside ed b x hx hPos v _ he hT _ huv)

theorem capacity_singleton_group_exact_fiber (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hx : CapacityFeasible ed b x) (hPos : ∀ e,0<x e)
    (v : V) (S : Finset E) (he : ∀ e∈S,ed e={v}) (hT : (∑ e∈S,x e)=(b v:ℝ)) :
    S=singletonLabels ed v := by
  classical
  ext e
  constructor
  · exact fun H => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he e H⟩
  · intro H
    have HE : ed e={v} := (Finset.mem_filter.mp H).2
    exact capacity_tight_singletons_no_outside ed b x hx hPos v S he hT e (by simp [HE])

theorem capacity_singleton_group_discount_sum (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (v : V) (S : Finset E) (he : ∀ e∈S,ed e={v}) (hT : (∑ e∈S,x e)=(b v:ℝ)) :
    (∑ e∈S,edgeMass ed x e)=(b v:ℝ) := by
  calc
    _ = ∑ e∈S,x e := by
      apply Finset.sum_congr rfl
      intro e h
      simp [edgeMass,he e h,discount,rankFactor]
    _ = _ := hT

/-- The face is expressed literally by the saturation equations:
singleton fibers equal integer capacities, and plane groups equal one. -/
theorem capacity_residual_literal_equations (ed : E→Finset V) (b : V→ℕ) (x p : E→ℝ)
    (hx : CapacityFeasible ed b x) (hPos : ∀ e,0<x e) :
    p∈capacityPrescribedFace ed b x ↔ p∈CapacityLawHull ed b ∧
      (∀ v,(∑ e∈singletonLabels ed v,x e)=(b v:ℝ)→
        (∑ e∈singletonLabels ed v,p e)=(b v:ℝ)) ∧
      (∀ S,IsCapacityPlaneGroup ed b x (fun _ => 0) S→(∑ e∈S,p e)=1) := by
  classical
  constructor
  · intro H
    refine ⟨H.1,?_,?_⟩
    · intro v hT
      exact (H.2 _ (Or.inl (capacity_tight_singletons_group ed b x hx hPos v hT))).trans
        (capacity_singleton_group_discount_sum ed b x v _ (fun e he => (Finset.mem_filter.mp he).2) hT)
    · intro S hS
      exact (H.2 S (Or.inr hS)).trans (saturated_plane_group_mass ed x (fun _ => 0) S hS.1)
  · rintro ⟨H,hS,hP⟩
    refine ⟨H,fun S HS => ?_⟩
    rcases HS with ⟨v,he,hT,_,_⟩|hG
    · have HH := capacity_singleton_group_exact_fiber ed b x hx hPos v S he hT
      have hSum := hS v (HH ▸ hT)
      rw [← HH] at hSum
      exact hSum.trans (capacity_singleton_group_discount_sum ed b x v S he hT).symm
    · exact (hP S hG).trans (saturated_plane_group_mass ed x (fun _ => 0) S hG.1).symm

#print axioms capacity_residual_literal_equations
end
end FKS
