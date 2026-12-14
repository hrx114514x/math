import Suite.FKSGroupSixUsed
import Suite.FKSSixVertexException

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The second six-vertex exception: an all-rejected component with one
size-three covering side of total rank seven and five links cannot have
a six-leaf star at a rank-two pivot. The proof uses the actual labels,
center misses, cover geometry, and maximum-weight exchange. -/
theorem actual_second_six_star_excluded
    (edges : E → Finset V) (h : E → ℝ) (s t a b : Finset E)
    (assS : BlockerAssignment edges h s) (assT : BlockerAssignment edges h t)
    (c : E → Option V) (f : E) (X : Finset E) (center : V) (leaf : E → V)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hasa : a.biUnion (blockers edges t) ⊆ b)
    (hbsb : b.biUnion (blockers edges s) ⊆ a)
    (hf : f ∈ a) (hsmall : (edges f).card = 2)
    (hX : 6 ≤ X.card) (he : ∀ e ∈ X, edges e = {center,leaf e})
    (hlab : ∀ e ∈ X, assS.partLabel c e = Sum.inl f)
    (hmiss : ∀ e ∈ t, center ∉ edges e)
    (hcardb : b.card = 3)
    (hrankb : (∑ e ∈ b, (edges e).card) = 7)
    (hdegree : (∑ e ∈ b, (blockers edges s e).card) = 5)
    (hf_rej : h (assT.pivot f) < 2 * loss edges t h f)
    (hb_rej : ∀ e ∈ b, h (assS.pivot e) < 2 * loss edges s h e) :
    False := by
  classical
  have hpos (x : E) := (hh x).le
  have hcf := labelled_small_pivot_contains_center assS c f X center leaf hedge hh hs hli (ha hf)
    (by omega) he hlab
  have h1 : ((edges f).erase center).card = 1 := by
    rw [Finset.card_erase_of_mem hcf,hsmall]
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp h1
  have hshape : edges f = {center,l} := by rw [← Finset.insert_erase hcf,hl]
  obtain ⟨g0,hg0,_⟩ := assS.label_active_leaf_cover c t a b f f center l hedge hh hs ht
    ha hb hasa hbsb hf (assS.partLabel_pivot c hedge hh hs.1 (ha hf)) hshape hmiss
  have hgb : g0 ∈ b := hg0.1.1
  have hgt : g0 ∈ t := hb hgb
  have hg_eq := hg0.2.1
  have hfblk : f ∈ blockers edges s g0 := by
    have HK : g0 ∈ blockers edges t f := by simp [hg_eq]
    exact Finset.mem_filter.mpr ⟨ha hf,fun H => (Finset.mem_filter.mp HK).2 H.symm⟩
  have hpf : assT.pivot f = g0 := by simpa [hg_eq] using assT.mem f
  have hf_lt : h f < h g0/2 := by
    rw [hpf, loss, hg_eq,Finset.sum_singleton] at hf_rej
    linarith only [hf_rej]
  have hleaf (g : E) (_ : g ∈ b) (hcg : (blockers edges s g).card = 1)
      (r : E) (hr : r ∈ blockers edges s g) : h g ≤ h r := by
    have hgeq : blockers edges s g = {r} := by
      have H : ({r}:Finset E) ⊆ blockers edges s g := by simpa using hr
      exact (Finset.eq_of_subset_of_card_le H (by simp [hcg])).symm
    have H := optimum_exchange_bound edges h s {g} hedge hs (by simp [Matching])
    simpa [hgeq] using H
  have hgdeg : 2 ≤ (blockers edges s g0).card := by
    by_contra! Hz
    have Hp := Finset.card_pos.mpr (show (blockers edges s g0).Nonempty from ⟨f,hfblk⟩)
    have H := hleaf g0 hgb (by omega) f hfblk
    linarith only [hf_lt,H,hh g0]
  let L := X.image leaf
  have hliL : Set.InjOn leaf (X : Set E) := by
    intro p hp q hq H
    apply hli.injective
    funext v
    simp [incidence,he p hp,he q hq,H]
  have hL6 : 6 ≤ L.card := by simpa [L,Finset.card_image_of_injOn hliL] using hX
  have hL : L ⊆ b.biUnion edges := by
    intro v hv
    obtain ⟨e,hXe,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨g,hg,_⟩ := assS.label_active_leaf_cover c t a b e f center (leaf e)
      hedge hh hs ht ha hb hasa hbsb hf (hlab e hXe) (he e hXe) hmiss
    exact Finset.mem_biUnion.mpr ⟨g,hg.1.1,hg.1.2⟩
  let full := fullyCoveredSide edges b L
  have Hfull : 2 ≤ full.card :=
    two_of_three_fully_covered edges b L (matching_subset hb ht.1) hcardb hrankb hL hL6
  have N := no_two_fully_used_coverers b full (blockers edges s) f g0 h h
    hcardb (Finset.filter_subset _ _) hgb hfblk hgdeg ?_ ?_ hdegree ?_ hleaf hf_lt ?_
  · omega
  · intro g hbg Hg
    have H : g ∈ blockers edges t f :=
      Finset.mem_filter.mpr ⟨hb hbg,fun Hd => (Finset.mem_filter.mp Hg).2 Hd.symm⟩
    simpa [hg_eq] using H
  · intro g hbg
    exact maximalWeight_meets edges hedge h hh s hs g
  · intro g hfull r hr hrf
    exact actual_full_cover_strict_weight assS c t a b f X center leaf hedge hh hs ht
      ha hb hasa hbsb hf he hlab hmiss g hfull r hr hrf
  · intro r hr
    have H := assS.highest g0 r hr
    have J := hb_rej g0 hgb
    unfold loss at J
    linarith only [H,J]

#print axioms actual_second_six_star_excluded
end
end FKS
