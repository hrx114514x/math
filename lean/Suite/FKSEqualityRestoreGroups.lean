import Suite.FKSEqualityZeroPrice
import Suite.FKSEqualityGroupMass

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem saturatedSingletonGroup_lift (ed : E → Finset V) (x w : E → ℝ)
    (H : E → Prop) [DecidablePred H]
    (hD : ∀ e f, H e → ¬H f → Disjoint (ed e) (ed f))
    (S : Finset {e : E // H e})
    (hS : IsSaturatedSingletonGroup (fun e => ed e.val) (fun e => x e.val) (fun e => w e.val) S) :
    IsSaturatedSingletonGroup ed x w (S.map ⟨Subtype.val,Subtype.val_injective⟩) := by
  classical
  obtain ⟨v,hE,hL,hI,hP⟩ := hS
  refine ⟨v,?_,by simpa only [Finset.sum_map] using hL,?_,?_⟩
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hf
    exact hE j hj
  · intro f hf g hg
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hf
    by_cases H' : H g
    · have Hne : (⟨g,H'⟩ : {e : E // H e})∉S := fun Hs =>
        hg (Finset.mem_map.mpr ⟨⟨g,H'⟩,Hs,rfl⟩)
      exact hI j hj ⟨g,H'⟩ Hne
    · exact hD j.val g j.property H'
  · intro f hf g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hf
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hg
    exact hP i hi j hj

theorem saturatedGroup_lift (ed : E → Finset V) (x w : E → ℝ)
    (H : E → Prop) [DecidablePred H]
    (hD : ∀ e f, H e → ¬H f → Disjoint (ed e) (ed f))
    (S : Finset {e : E // H e})
    (hS : IsSaturatedGroup (fun e => ed e.val) (fun e => x e.val) (fun e => w e.val) S) :
    IsSaturatedGroup ed x w (S.map ⟨Subtype.val,Subtype.val_injective⟩) :=
  hS.elim (fun h => Or.inl (saturatedSingletonGroup_lift ed x w H hD S h))
    (fun h => Or.inr (saturatedPlaneGroup_lift ed x w H hD S h))

theorem positive_edge_disjoint_tight_subtype_group (ed : E → Finset V) (x w : E → ℝ)
    (hx : Feasible ed x) (H : E → Prop) [DecidablePred H]
    (S : Finset {e : E // H e})
    (hS : IsSaturatedGroup (fun e => ed e.val) (fun e => x e.val) (fun e => w e.val) S)
    (f : {e : E // H e}) (hf : f∈S) (g : E) (hg : ¬H g) (hG : 0 < x g) :
    Disjoint (ed f.val) (ed g) := by
  classical
  rw [Finset.disjoint_left]
  intro v hvF hvG
  let X := {e : E // H e}
  let Q : Finset X := S.filter (fun e => v∈ed e.val)
  let I : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have hsum : (∑ j∈Q.map I,x j)=1 := by
    rw [Finset.sum_map]
    exact saturated_group_tight (fun j : X => ed j.val) (fun j => x j.val) (fun j => w j.val)
      S hS f hf v hvF
  have hsub : insert g (Q.map I) ⊆ vertexRow ed v := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvG⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have Hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hx.1 j)
  have hj : g∉Q.map I := by
    intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact hg j.property
  rw [Finset.sum_insert hj,hsum] at Hle
  exact (not_le_of_gt (lt_add_of_pos_left 1 hG)) (Hle.trans (hx.2 v))

theorem supporting_price_nonnegative (ed : E → Finset V) (x w : E → ℝ) (M : ℝ)
    (hne : ∀ e, (ed e).Nonempty) (hxp : ∀ e, 0 < x e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M) (hx : x ∈ optimalFracFace ed w M) :
    ∀ e, 0 ≤ w e := by
  classical
  obtain ⟨p,hp,hy⟩ := general_nonuniform_FKS ed hne x hx.1
  have hEq : objective w (marginal p)=M := by
    rw [show marginal p=edgeMass ed x from funext hy,← adjustedPrice_eval]
    exact hx.2
  intro e
  have hY : 0 < marginal p e := by
    rw [hy e]
    exact mul_pos (discount_pos_of_edge _ (hne e)) (hxp e)
  obtain ⟨s,he,hs⟩ := marginal_pos_has_supported_matching p hp.1 e hY
  have hS := law_score_equal_on_support ed w M p hp ht hEq s hs
  have hMatch : Matching ed (s.erase e) :=
    fun i hi j hj hn => (hp.2.2 s hs) i (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2 hn
  have hB := ht _ hMatch
  have H := Finset.sum_erase_add s w he
  change matchingScore w (s.erase e)+w e=matchingScore w s at H
  linarith only [hB,H,hS]

/-- Each positive supporting price belongs to a whole saturated
    component of the original positive support, even when zero prices
    were first deleted from an overlapping hypergraph. -/
theorem supporting_price_positive_groups (ed : E → Finset V) (x w : E → ℝ) (M : ℝ)
    (he : ∀ e, (ed e).Nonempty) (hxp : ∀ e, 0 < x e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M) (hx : x ∈ optimalFracFace ed w M) :
    ∀ e, 0 < w e → ∃ S : Finset E, e∈S ∧ (∀ f∈S, 0 < w f) ∧ IsSaturatedGroup ed x w S := by
  classical
  let H (e : E) : Prop := 0 < w e
  let X := {e : E // H e}
  let ed' (e : X) := ed e.val
  let x' (e : X) := x e.val
  let w' (e : X) := w e.val
  have hnon := supporting_price_nonnegative ed x w M he hxp ht hx
  have hNull (f : E) (hf : ¬H f) : w f=0 := le_antisymm (le_of_not_gt hf) (hnon f)
  have ⟨hX,hB⟩ := optimalFracFace_restrict_zero_price ed w M ht x hx H hNull
  have hGroups := positive_optimum_saturated_groups ed' x' w' M
    (fun e => he e.val) (fun e => hxp e.val) (fun e => e.property) hB hX
  have hD (a b : E) (ha : H a) (hb : ¬H b) : Disjoint (ed a) (ed b) := by
    obtain ⟨P,hP,hG⟩ := hGroups ⟨a,ha⟩
    exact positive_edge_disjoint_tight_subtype_group ed x w hx.1 H P hG ⟨a,ha⟩ hP b hb (hxp b)
  intro e he
  obtain ⟨G,hG,hSat⟩ := hGroups ⟨e,he⟩
  refine ⟨G.map ⟨Subtype.val,Subtype.val_injective⟩,Finset.mem_map.mpr ⟨⟨e,he⟩,hG,rfl⟩,?_,?_⟩
  · intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hf
    exact j.property
  · exact saturatedGroup_lift ed x w H hD G hSat

#print axioms supporting_price_nonnegative
#print axioms supporting_price_positive_groups
end
end FKS
