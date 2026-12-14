import Suite.FKSGroupSixGround

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def fullyCoveredSide (edges : E → Finset V) (b : Finset E) (L : Finset V) : Finset E :=
  open Classical in b.filter (fun g => edges g ⊆ L)

/-- If six different covered points lie in a three-edge matching whose
ranks sum to seven, at least two edges are fully used. -/
theorem two_of_three_fully_covered (edges : E → Finset V) (b : Finset E) (L : Finset V)
    (hb : Matching edges b) (hb3 : b.card = 3)
    (hrank : (∑ g ∈ b,(edges g).card) = 7)
    (hL : L ⊆ b.biUnion edges) (hL6 : 6 ≤ L.card) :
    2 ≤ (fullyCoveredSide edges b L).card := by
  classical
  let U := b.biUnion edges
  let full := fullyCoveredSide edges b L
  let bad := b \ full
  have Hsub : full ⊆ b := Finset.filter_subset _ _
  have hU : U.card = 7 := by
    rw [Finset.card_biUnion (fun e he f hf hn => hb e he f hf hn),hrank]
  have hunused : (U \ L).card ≤ 1 := by
    rw [Finset.card_sdiff hL,hU]
    omega
  have hbad (g : E) (hg : g ∈ bad) : ∃ v, v ∈ edges g ∧ v ∈ U \ L := by
    obtain ⟨hgb,hnot⟩ := Finset.mem_sdiff.mp hg
    have hh : ¬ edges g ⊆ L := fun hs => hnot (Finset.mem_filter.mpr ⟨hgb,hs⟩)
    obtain ⟨v,hvg,hvl⟩ := Finset.not_subset.mp hh
    exact ⟨v,hvg,Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨g,hgb,hvg⟩,hvl⟩⟩
  have hBc : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro g hg j hj
    by_cases H : g = j
    · exact H
    exfalso
    obtain ⟨v,hvg,hv⟩ := hbad g hg
    obtain ⟨u,huj,hu⟩ := hbad j hj
    have E := Finset.card_le_one.mp hunused v hv u hu
    exact Finset.disjoint_left.mp (hb g (Finset.mem_sdiff.mp hg).1 j (Finset.mem_sdiff.mp hj).1 H)
      hvg (E.symm ▸ huj)
  have HE := Finset.card_sdiff Hsub
  change bad.card = b.card-full.card at HE
  have Hfull := Finset.card_le_card Hsub
  change 2 ≤ full.card
  omega

/-- Every opposite-side neighbor of a fully used covering vertex, apart
from the pivot itself, has strictly smaller weight. This is the geometry
behind the second six-vertex exception. -/
theorem actual_full_cover_strict_weight
    {edges : E → Finset V} {h : E → ℝ} {s : Finset E}
    (assign : BlockerAssignment edges h s) (c : E → Option V)
    (t a b : Finset E) (f : E) (X : Finset E) (center : V) (leaf : E → V)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hasa : a.biUnion (blockers edges t) ⊆ b)
    (hbsb : b.biUnion (blockers edges s) ⊆ a)
    (hf : f ∈ a)
    (he : ∀ e ∈ X, edges e = {center,leaf e})
    (hlab : ∀ e ∈ X, assign.partLabel c e = Sum.inl f)
    (hmiss : ∀ g ∈ t, center ∉ edges g)
    (g : E) (hg : g ∈ fullyCoveredSide edges b (X.image leaf))
    (r : E) (hr : r ∈ blockers edges s g) (hrf : r ≠ f) :
    h r < h g := by
  classical
  obtain ⟨hgb,hfull⟩ := Finset.mem_filter.mp hg
  obtain ⟨hrs,hrmeet⟩ := Finset.mem_filter.mp hr
  obtain ⟨v,hv⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hrmeet
  obtain ⟨hvg,hvr⟩ := Finset.mem_inter.mp hv
  obtain ⟨e,hXe,rfl⟩ := Finset.mem_image.mp (hfull hvg)
  obtain ⟨g',hg',_⟩ := assign.label_active_leaf_cover c t a b e f center (leaf e)
    hedge hh hs ht ha hb hasa hbsb hf (hlab e hXe) (he e hXe) hmiss
  have H : g = g' := by
    by_contra H
    exact Finset.disjoint_left.mp (ht.1 g (hb hgb) g' (hb hg'.1.1) H) hvg hg'.1.2
  have hre : r ∈ blockers edges s e :=
    Finset.mem_filter.mpr ⟨hrs,fun hd => Finset.disjoint_left.mp hd (by simp [he e hXe]) hvr⟩
  have HH := hg'.2.2.2.2 r hre hrf
  have HH' := hg'.2.2.2.1
  rw [← H] at HH'
  have Hpos := hh f
  linarith only [HH,HH',Hpos]

#print axioms two_of_three_fully_covered
#print axioms actual_full_cover_strict_weight
end
end FKS
