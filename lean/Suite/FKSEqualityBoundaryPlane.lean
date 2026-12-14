import Suite.FKSEqualityBoundaryZero
import Suite.FKSEqualitySaturatedPlane

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [DecidableEq C] [Fintype C]

/-- A plane carried by the actual edge labels, with no repeated parallel
    labels here (parallel copies are dealt with outside basic supports). -/
structure SupportedPlane (edges : E → Finset V) (x : E → ℝ) where
  k : ℕ
  two_le : 2 ≤ k
  rank_exact : ∀ e, (edges e).card=k
  weight_exact : ∀ e, x e=1/(k:ℝ)
  label_count : Fintype.card E=k*(k-1)+1
  point_count : (usedVertices edges).card=k*(k-1)+1
  line_intersection : ∀ e f, e ≠ f → (edges e ∩ edges f).card=1
  tight_points : ∀ v, v ∈ usedVertices edges → (vertexRow edges v).card=k ∧
      MatroidBounds.rankLoad x (vertexRow edges v)=1
  unique_line : ∀ v w, v ∈ usedVertices edges → w ∈ usedVertices edges → v ≠ w →
      ∃! e, v ∈ edges e ∧ w ∈ edges e

theorem clique_load_subtype (ed : E → Finset V) (x : E → ℝ) (label : E → C) (c : C) (v : V) :
    (∑ f ∈ vertexRow (fun e : {e : E // label e=c} => ed e.val) v, x f.val) =
      ∑ f ∈ (vertexRow ed v).filter (fun e => label e=c), x f := by
  classical
  change (∑ f ∈ Finset.univ.filter (fun e : {e : E // label e=c} => v ∈ ed e.val), x f.val) = _
  simp only [vertexRow,Finset.sum_filter]
  rw [← Finset.subtype_univ (fun a : E => label a=c), Finset.sum_subtype_eq_sum_filter
    (fun a : E => if v ∈ ed a then x a else 0),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hL : label e=c <;> by_cases hv : v∈ed e <;> simp [hL,hv]

theorem clique_isolated_of_tight_points (ed : E → Finset V) (x : E → ℝ)
    (label : E → C) (c : C) (hx : Feasible ed x) (hxpos : ∀ e, 0 < x e)
    (P : SupportedPlane (fun e : {e : E // label e=c} => ed e.val) (fun e => x e.val))
    (e f : E) (he : label e=c) (hf : label f≠c) : Disjoint (ed e) (ed f) := by
  classical
  rw [Finset.disjoint_left]
  intro v hvE hvF
  let R (v : V) := (vertexRow ed v).filter (fun e => label e=c)
  let edgeC (e : {e : E // label e=c}) := ed e.val
  have hv : v ∈ usedVertices edgeC := Finset.mem_biUnion.mpr ⟨⟨e,he⟩,Finset.mem_univ _,hvE⟩
  have H := (P.tight_points v hv).2
  change (∑ e ∈ vertexRow edgeC v, x e.val)=1 at H
  rw [clique_load_subtype ed x label c v] at H
  have hsub : insert f (R v) ⊆ vertexRow ed v := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|hh
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvF⟩
    · exact (Finset.mem_filter.mp hh).1
  have hle : (∑ e ∈ insert f (R v), x e) ≤ ∑ e∈vertexRow ed v, x e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e)
  have hf' : f ∉ R v := fun h => hf (Finset.mem_filter.mp h).2
  rw [Finset.sum_insert hf'] at hle
  change x f + ∑ e ∈ (vertexRow ed v).filter (fun e => label e=c), x e ≤ _ at hle
  rw [H] at hle
  exact (not_le_of_gt (lt_add_of_pos_left 1 (hxpos f))) (hle.trans (hx.2 v))

theorem saturated_partition_clique_plane (ed : E → Finset V) (x : E → ℝ)
    (label : E → C) (c : C) (hx : Feasible ed x) (hxpos : ∀ e, 0 < x e)
    (hsmall : ∀ e, 2 ≤ (ed e).card) (hInject : Function.Injective ed)
    (hcl : CliquePartition ed label) (hY : cliqueMass label (edgeMass ed x) c = 1)
    (e : E) (he : label e=c) :
    Nonempty (SupportedPlane (fun e : {e : E // label e=c} => ed e.val) (fun e => x e.val)) := by
  classical
  let Z := {e : E // label e=c}
  let edges (z : Z) := ed z.val
  let xZ (z : Z) := x z.val
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image (Finset.univ : Finset Z)
    (fun z => (edges z).card) ⟨⟨e,he⟩, Finset.mem_univ _⟩
  have hZ : Feasible edges xZ := by
    refine ⟨fun z => hx.1 z.val,fun v => ?_⟩
    change (∑ f ∈ vertexRow edges v, x f.val) ≤ 1
    rw [clique_load_subtype ed x label c]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun f _ _ => hx.1 f)).trans (hx.2 v)
  have H : (∑ z,edgeMass edges xZ z)=1 := by
    change (∑ z : Z,edgeMass ed x z.val)=1
    rw [← Finset.subtype_univ (fun a : E => label a=c), Finset.sum_subtype_eq_sum_filter
      (fun a => edgeMass ed x a) ]
    exact hY
  obtain ⟨hK,hW,hN,hVc,hI,hT,hU⟩ := saturated_injective_clique_is_plane
    edges xZ z (hsmall z.val) (fun g => hz g (Finset.mem_univ _))
    (fun _ _ h => Subtype.ext (hInject h)) hZ (fun z => hxpos z.val)
    (fun i j => hcl i.val j.val (i.property.trans j.property.symm)) H
  exact ⟨⟨_,hsmall z.val,hK,hW,hN,hVc,hI,hT,hU⟩⟩

variable {ed : E → Finset V}

theorem EqualityBoundaryLaw.actual_clique_is_plane (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (hc : c ∈ (d.assignment he s hs).allTieChoices)
    (f : E) (hf : f ∈ s) :
    Nonempty (SupportedPlane
      (fun e : {e : E // (d.assignment he s hs).partLabel c e = Sum.inl f} => ed e.val)
      (fun e => d.x e.val)) := by
  let A := d.assignment he s hs
  have hf' : A.partLabel c f = .inl f := A.partLabel_pivot c he d.weight_pos
    (d.maximizing s hs).1 hf
  exact saturated_partition_clique_plane ed d.x (A.partLabel c) (.inl f)
    d.extreme.1 d.fractional_pos d.no_singleton d.support_no_parallel
    (A.retained_partition c he d.weight_pos (d.maximizing s hs))
    (d.retained_cliques_exact v₀ he s hs c hc f hf) f hf'

#print axioms clique_isolated_of_tight_points
#print axioms EqualityBoundaryLaw.actual_clique_is_plane
end
end FKS
