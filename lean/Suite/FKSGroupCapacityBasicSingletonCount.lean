import Suite.FKSGroupCapacityBasicAvoid
import Suite.FKSGroupCapacitySingletonExchange

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def singletonLabels (ed : E→Finset V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => ed e={v})

theorem basic_forced_singleton_vertex_filter (ed : E→Finset V) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (v : V) :
    ((capacityForcedOutside (fun e => 0<x e ∧ 2≤(ed e).card) x).filter (fun e => v∈ed e)) =
      (singletonLabels ed v).filter (fun e => x e=1) := by
  classical
  ext e
  simp only [capacityForcedOutside,singletonLabels,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨H,hx⟩,hv⟩
    have hC : (ed e).card=1 := by
      have hP : 0<x e := by rw [hx]; norm_num
      have hR : ¬2≤(ed e).card := fun z => H ⟨hP,z⟩
      have := (hne e).card_pos
      omega
    obtain ⟨w,Hw⟩ := Finset.card_eq_one.mp hC
    have HE : v=w := by simpa [Hw] using hv
    exact ⟨Hw.trans (by rw [HE]),hx⟩
  · rintro ⟨hE,hx⟩
    refine ⟨⟨fun H => ?_,hx⟩,by simp [hE]⟩
    have hR := H.2
    simp [hE] at hR

theorem capacity_basic_singleton_count_le (ed : E→Finset V) (b : V→ℕ)
    (x : E→ℝ) (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x)
    (v : V) :
    ((singletonLabels ed v).filter (fun e => x e=1)).card≤b v := by
  classical
  rw [← basic_forced_singleton_vertex_filter ed x hne v]
  let F := capacityForcedOutside (fun e => 0<x e ∧ 2≤(ed e).card) x
  have Hsub : F.filter (fun e => v∈ed e) ⊆ incidentEdges ed v := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  have Hsum : ((F.filter (fun e => v∈ed e)).card:ℝ) =
      ∑ e∈F.filter (fun e => v∈ed e),x e := by
    have HC : (∑ e∈F.filter (fun e => v∈ed e),(1:ℝ))=((F.filter (fun e => v∈ed e)).card:ℝ) := by simp
    rw [← HC]
    apply Finset.sum_congr rfl
    intro e he
    exact ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2).symm
  have HB : ((F.filter (fun e => v∈ed e)).card:ℝ)≤(b v:ℝ) := by
    rw [Hsum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun e _ _ => (hx.1 e).1)).trans (hx.2 v)
  exact_mod_cast HB

theorem capacity_basic_singleton_count_or_all (ed : E→Finset V) (b : V→ℕ)
    (x w : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hw : ∀ e,0<w e)
    (H : x∈(capacitySet ed b).extremePoints ℝ)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) (v : V) :
    ((singletonLabels ed v).filter (fun e => x e=1)).card=b v ∨
      ∀ e∈singletonLabels ed v,x e=1 := by
  classical
  by_cases HB : b v≤((singletonLabels ed v).filter (fun e => x e=1)).card
  · exact Or.inl (le_antisymm (capacity_basic_singleton_count_le ed b x hne H.1 v) HB)
  right
  obtain ⟨m,hm,hmS,hFs,hmV⟩ := capacity_basic_optimum_avoids_nonsingletons ed b x w hne hw H hs v
  let F := capacityForcedOutside (fun e => 0<x e ∧ 2≤(ed e).card) x
  have HF : F⊆m := hFs
  let N := m \ F
  have HA : F∪N=m := by
    ext e
    have HH : e∈F→e∈m := fun h => HF h
    simp only [N,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hfit : CapacityMatching ed b (F∪N) := HA.symm ▸ hm
  have hopt : capacityPrice w (F∪N)=(∑ e,w e*(discount (ed e).card*x e)) := by rw [HA,hmS]
  have hroom : projectedDegree ed F v<b v := by
    unfold projectedDegree F
    rw [basic_forced_singleton_vertex_filter ed x hne v]
    exact lt_of_not_ge HB
  have hA := optimal_capacity_all_singletons_when_plane_choices_avoid ed b w _ hs
    F N v hfit hopt
    (fun e he => (hmV e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2).2) hroom
  intro e he
  have he' : ed e={v} := (Finset.mem_filter.mp he).2
  exact (Finset.mem_filter.mp (hA e he' (hw e))).2.2

#print axioms capacity_basic_singleton_count_or_all
end
end FKS
