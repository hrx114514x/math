import Suite.FKSEqualityAllPositivePlanes

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def IsSaturatedSingletonGroup (ed : E → Finset V) (x w : E → ℝ) (S : Finset E) : Prop :=
  ∃ v : V, (∀ f∈S, ed f={v}) ∧ (∑ f∈S,x f)=1 ∧
    (∀ f∈S, ∀ g, g∉S → Disjoint (ed f) (ed g)) ∧
    (∀ f∈S, ∀ g∈S, w f=w g)

def IsSaturatedGroup (ed : E → Finset V) (x w : E → ℝ) (S : Finset E) : Prop :=
  IsSaturatedSingletonGroup ed x w S ∨ IsSaturatedPlaneGroup ed x w S

/-- Necessity of the original equality types on a positive-price /
    positive-fractional restriction, with parallel and singleton labels. -/
theorem positive_optimum_saturated_groups (ed : E → Finset V) (x w : E → ℝ) (M : ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : ∀ e, 0 < x e) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M) (hface : x ∈ optimalFracFace ed w M) :
    ∀ e, ∃ S : Finset E, e∈S ∧ IsSaturatedGroup ed x w S := by
  classical
  obtain ⟨p,hp,hy⟩ := general_nonuniform_FKS ed he x hface.1
  have hm : objective w (marginal p)=M := by
    rw [show marginal p=edgeMass ed x from funext hy,← adjustedPrice_eval]
    exact hface.2
  have hMax (s : Finset E) (hs : 0 < p s) : MaximalWeight ed w s := by
    refine ⟨hp.2.2 s hs,fun t hT => ?_⟩
    change matchingScore w t ≤ matchingScore w s
    rw [law_score_equal_on_support ed w M p hp ht hm s hs]
    exact ht t hT
  have hSingle (v : V) (g : E) (hg : ed g={v}) := singleton_equality_group ed x w p
    he hface.1 hw hp hy hMax v g hg (hx g)
  intro e
  by_cases h1 : ∃ v, ed e={v}
  · obtain ⟨v,hv⟩ := h1
    let S := vertexRow ed v
    have heS : e∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hv]⟩
    obtain ⟨hLoad,hEq⟩ := hSingle v e hv
    have Hv (f : E) (hf : f∈S) : v∈ed f := (Finset.mem_filter.mp hf).2
    refine ⟨S,heS,Or.inl ⟨v,fun f hf => (hEq f (hx f) (Hv f hf)).1,hLoad,?_,?_⟩⟩
    · intro f hf g hg
      rw [(hEq f (hx f) (Hv f hf)).1,Finset.disjoint_singleton_left]
      intro H
      exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    · intro f hf g hg
      exact (hEq f (hx f) (Hv f hf)).2.trans (hEq g (hx g) (Hv g hg)).2.symm
  let H (j : E) : Prop := ¬∃ v, ed j={v}
  have hD (a b : E) (ha : H a) (hb : ¬H b) : Disjoint (ed a) (ed b) := by
    obtain ⟨v,hv⟩ := not_not.mp hb
    rw [hv,Finset.disjoint_singleton_right]
    intro hV
    exact ha ⟨v,(hSingle v b hv).2 a (hx a) hV |>.1⟩
  let X := {j : E // H j}
  let edges (j : X) := ed j.val
  let x' (j : X) := x j.val
  let w' (j : X) := w j.val
  obtain ⟨B,hB,hbound⟩ := optimalFracFace_restrict_disjoint ed w M he ht x hface H hD
  have hRank (j : X) : 2 ≤ (edges j).card := by
    have hPos := Finset.card_pos.mpr (he j.val)
    by_contra! h1
    change (ed j.val).card < 2 at h1
    exact j.property (Finset.card_eq_one.mp (by omega))
  obtain ⟨S,hES,hS⟩ := positive_nonsingleton_optimum_planes edges x' w' B hRank
    (fun j => hx j.val) (fun j => hw j.val) hbound hB (⟨e,h1⟩ : X)
  refine ⟨S.map ⟨Subtype.val,Subtype.val_injective⟩,Finset.mem_map.mpr ⟨⟨e,h1⟩,hES,rfl⟩,?_⟩
  exact Or.inr (saturatedPlaneGroup_lift ed x w H hD S hS)

#print axioms positive_optimum_saturated_groups
end
end FKS
