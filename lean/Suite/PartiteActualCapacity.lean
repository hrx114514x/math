import Suite.PartiteActualUnit
import Suite.FKSGroupCapacityRankSeed
import Suite.FKSGroupCapacitySampleUnion

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E U P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P]
variable {edges : E→Finset V} {b : V→ℕ} {x : E→ℝ}

theorem partite_cloned_exact_transversal (C : CloneRefinement edges b x U P)
    (p : P) (T : Finset V) :
    ((C.cloned p).filter (fun u=>C.vertex u∈T)).card=(edges (C.origin p)∩T).card := by
  classical
  have inj : Set.InjOn C.vertex (C.cloned p : Set U) :=
    Finset.card_image_iff.mp ((congrArg Finset.card (C.origin_proj p)).trans (C.origin_rank p).symm)
  have image : ((C.cloned p).filter (fun u=>C.vertex u∈T)).image C.vertex=
      edges (C.origin p)∩T := by
    ext v
    rw [←C.origin_proj,Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨M,N⟩:=Finset.mem_filter.mp hu
      exact ⟨Finset.mem_image_of_mem _ M,N⟩
    · rintro ⟨H,vt⟩
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp H
      exact ⟨u,Finset.mem_filter.mpr ⟨hu,vt⟩,rfl⟩
  rw [←image,Finset.card_image_of_injOn]
  exact fun u hu v hv H=>inj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 H

theorem partite_four_local_of_clone (C : CloneRefinement edges b x U P)
    (loc : PartiteFourLocal edges) : PartiteFourLocal C.cloned := by
  classical
  refine ⟨fun p=>C.origin_rank p ▸ loc.1 (C.origin p),?_⟩
  intro S hs meet
  have m (e : E) (he : e∈S.image C.origin) (f : E) (hf : f∈S.image C.origin) :
      (edges e∩edges f).Nonempty := by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp he
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨u,hu⟩:=meet p hp q hq
    have H:=Finset.mem_inter.mp hu
    refine ⟨C.vertex u,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · rw [←C.origin_proj]; exact Finset.mem_image_of_mem _ H.1
    · rw [←C.origin_proj]; exact Finset.mem_image_of_mem _ H.2
  obtain ⟨T,DT,HT⟩:=loc.2 (S.image C.origin) (hs.image _) m
  let W (i : Fin 4) := Finset.univ.filter (fun u=>C.vertex u∈T i)
  refine ⟨W,?_,?_⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro u hI hJ
    exact Finset.disjoint_left.mp (DT ne) (Finset.mem_filter.mp hI).2 (Finset.mem_filter.mp hJ).2
  · intro i p hp
    rw [show C.cloned p∩W i=(C.cloned p).filter (fun u=>C.vertex u∈T i) by
      ext u; simp [W,Finset.mem_inter]]
    exact (partite_cloned_exact_transversal C p (T i)).trans
      (HT i (C.origin p) (Finset.mem_image_of_mem _ hp))

/-- Exact original integral-capacity result, with the original
clique-local transversals preserved under physical unsplit cloning. -/
theorem partite_actual_integer_capacity_four_local
    (edges : E→Finset V) (loc : PartiteFourLocal edges) (b : V→ℕ) (x : E→ℝ)
    (hx : CapacityFeasible edges b x) :
    ∃ p : Finset E→ℝ,CapacityLaw edges b p ∧
      ∀ e,marginal p e=partiteTarget edges x e := by
  classical
  have Hc (v : V) : (∑ e∈incidentEdges edges v,x e)≤(b v:ℝ)+(0:ℝ) := by
    simpa only [add_zero] using hx.2 v
  obtain ⟨A,hA⟩:=capacity_actual_fractional_anchors edges x b (fun _=>0)
    hx.1 (fun e=>(by decide : 2≤4).trans (loc.1 e)) (fun _=>by norm_num) Hc
  let H (e : E) := (hx.1 e).1
  let F := A.fill H
  let C := F.buildRefinement H
  have L : PartiteFourLocal C.cloned := partite_four_local_of_clone C loc
  obtain ⟨p,hp,hm⟩:=partite_actual_unit_four_local C.cloned L C.weight C.weight_feasible
  let special (v : V) : CapacityClone (fun z=>b z+1) := ⟨v,0⟩
  have hU (v : V) : probabilitySlotUsed C.cloned p (special v)≤0 := by
    apply probabilitySlotUsed_le_load C.cloned p hp _ C.weight
    · intro j
      rw [hm]
      have R : (4:ℝ)≤(C.cloned j).card := by exact_mod_cast L.1 j
      have G : partiteDiscount (C.cloned j).card≤1 := by
        unfold partiteDiscount
        exact (div_le_iff₀ (by linarith only [R])).mpr (by linarith only [R])
      exact (mul_le_mul_of_nonneg_right G (C.weight_feasible.1 j)).trans_eq (one_mul _)
    · have Z := A.refinement_slot_load H v 0
      simpa only [hA v 0,if_pos rfl] using Z
  let sample (s : Finset F.Piece) := s.image C.origin
  refine ⟨pushWeights sample p,pushWeights_capacity_law edges b sample p hp.1 hp.2.1 ?_,?_⟩
  · intro s hs v
    have hz := zero_load_slot_absent C.cloned p hp (special v) (hU v) s hs
    exact clone_projected_degree_without_special b C rfl s (hp.2.2 s hs) v hz
  · intro e
    change marginal (pushWeights (fun s=>s.image C.origin) p) e=_
    rw [C.project_marginal p hp e]
    unfold partiteTarget
    rw [←C.weight_sum e,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hm]
    unfold partiteTarget
    rw [C.origin_rank,(Finset.mem_filter.mp hj).2]

#print axioms partite_four_local_of_clone
#print axioms partite_actual_integer_capacity_four_local
end
end FKS
