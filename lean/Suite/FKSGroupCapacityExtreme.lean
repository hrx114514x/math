import Suite.FKSGroupCapacityUniformExtreme
import Suite.FKSGroupCapacityFill

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def capacitySet (ed : E→Finset V) (b : V→ℕ) : Set (E→ℝ) :=
  {x | (∀ e,0≤x e ∧ x e≤1) ∧ ∀ v,(∑ e∈incidentEdges ed v,x e)≤(b v:ℝ)}

theorem capacity_not_extreme_direction (ed : E→Finset V) (b : V→ℕ) (x d : E→ℝ) (e : E)
    (hn : d e≠0)
    (hp : (fun j => x j+d j)∈capacitySet ed b)
    (hm : (fun j => x j-d j)∈capacitySet ed b) :
    x ∉ (capacitySet ed b).extremePoints ℝ := by
  intro H
  have HO : x∈openSegment ℝ (fun j => x j+d j) (fun j => x j-d j) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext j
    change (1/2:ℝ)*(x j+d j)+(1/2)*(x j-d j)=x j
    ring
  have HE := congrFun (H.2 hp hm HO).1 e
  change x e+d e=x e at HE
  exact hn (by linarith only [HE])

theorem capacity_local_basis_sum (ed : E→Finset V) (e : E) (v : V) :
    (∑ j∈incidentEdges ed v,singletonBasis e j)=if v∈ed e then 1 else 0 := by
  classical
  simp [singletonBasis,incidentEdges]

/-- Two labels with identical incidence cannot be strictly fractional
in one basic feasible point. The argument does not require singleton
edges or a claim about their prices. -/
theorem capacity_extreme_fractional_parallel_unique (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (H : x∈(capacitySet ed b).extremePoints ℝ)
    (e f : E) (hef : ed e=ed f) (he : 0<x e ∧ x e<1) (hf : 0<x f ∧ x f<1) :
    e=f := by
  classical
  by_contra hEF
  have hx : (∀ j,0≤x j ∧ x j≤1) ∧ ∀ v,(∑ j∈incidentEdges ed v,x j)≤(b v:ℝ) := H.1
  let δ := min (min (x e) (1-x e)) (min (x f) (1-x f))
  have hp : 0<δ := lt_min (lt_min he.1 (sub_pos.mpr he.2)) (lt_min hf.1 (sub_pos.mpr hf.2))
  have de₀ : δ≤x e := (min_le_left _ _).trans (min_le_left _ _)
  have de₁ : δ≤1-x e := (min_le_left _ _).trans (min_le_right _ _)
  have df₀ : δ≤x f := (min_le_right _ _).trans (min_le_left _ _)
  have df₁ : δ≤1-x f := (min_le_right _ _).trans (min_le_right _ _)
  let d (j : E) := δ*(singletonBasis e j-singletonBasis f j)
  have hdE : d e=δ := by simp [d,singletonBasis,hEF]
  have hdF : d f= -δ := by simp [d,singletonBasis,Ne.symm hEF]
  have hb (j : E) : (0≤x j+d j ∧ x j+d j≤1) ∧ (0≤x j-d j ∧ x j-d j≤1) := by
    by_cases HJ : j=e
    · subst j
      rw [hdE]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · by_cases HK : j=f
      · subst j
        rw [hdF]
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
      · simp [d,singletonBasis,HJ,HK,(hx.1 j).1,(hx.1 j).2] <;> exact hx.1 j
  have hd (v : V) : (∑ j∈incidentEdges ed v,d j)=0 := by
    simp [d,← Finset.mul_sum,Finset.sum_sub_distrib,capacity_local_basis_sum,hef]
  refine capacity_not_extreme_direction ed b x d e (by simpa [hdE] using hp.ne') ?_ ?_ H
  · refine ⟨fun j => (hb j).1,fun v => ?_⟩
    rw [Finset.sum_add_distrib,hd,add_zero]
    exact hx.2 v
  · refine ⟨fun j => (hb j).2,fun v => ?_⟩
    rw [Finset.sum_sub_distrib,hd,sub_zero]
    exact hx.2 v

theorem capacity_extreme_fractional_singleton_tight (ed : E→Finset V) (b : V→ℕ)
    (x : E→ℝ) (H : x∈(capacitySet ed b).extremePoints ℝ)
    (v : V) (e : E) (he : ed e={v}) (h : 0<x e ∧ x e<1) :
    (∑ j∈incidentEdges ed v,x j)=(b v:ℝ) := by
  classical
  have hx : (∀ j,0≤x j ∧ x j≤1) ∧ ∀ z,(∑ j∈incidentEdges ed z,x j)≤(b z:ℝ) := H.1
  by_contra hn
  have hsl : (∑ j∈incidentEdges ed v,x j)<(b v:ℝ) := lt_of_le_of_ne (hx.2 v) hn
  let δ := min (min (x e) (1-x e)) ((b v:ℝ)-∑ j∈incidentEdges ed v,x j)
  have hp : 0<δ := lt_min (lt_min h.1 (sub_pos.mpr h.2)) (sub_pos.mpr hsl)
  have de₀ : δ≤x e := (min_le_left _ _).trans (min_le_left _ _)
  have de₁ : δ≤1-x e := (min_le_left _ _).trans (min_le_right _ _)
  have ds : δ≤(b v:ℝ)-∑ j∈incidentEdges ed v,x j := min_le_right _ _
  let d (j : E) := δ*singletonBasis e j
  have hdE : d e=δ := by simp [d,singletonBasis]
  have hb (j : E) : (0≤x j+d j ∧ x j+d j≤1) ∧ (0≤x j-d j ∧ x j-d j≤1) := by
    by_cases HJ : j=e
    · subst j
      rw [hdE]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · simp [d,singletonBasis,HJ,(hx.1 j).1,(hx.1 j).2] <;> exact hx.1 j
  have hd (z : V) : (∑ j∈incidentEdges ed z,d j)=if z=v then δ else 0 := by
    rw [show (∑ j∈incidentEdges ed z,d j)=δ*(∑ j∈incidentEdges ed z,singletonBasis e j) by
      simp only [d,Finset.mul_sum]]
    rw [capacity_local_basis_sum,he]
    by_cases H : z=v <;> simp [H]
  refine capacity_not_extreme_direction ed b x d e (by simpa [hdE] using hp.ne') ?_ ?_ H
  · refine ⟨fun j => (hb j).1,fun z => ?_⟩
    rw [Finset.sum_add_distrib,hd]
    by_cases H : z=v
    · subst z
      rw [if_pos rfl]
      linarith only [ds]
    · simpa [H] using hx.2 z
  · refine ⟨fun j => (hb j).2,fun z => ?_⟩
    rw [Finset.sum_sub_distrib,hd]
    split <;> linarith only [hx.2 z,hp]

#print axioms capacity_extreme_fractional_parallel_unique
#print axioms capacity_extreme_fractional_singleton_tight
end
end FKS
