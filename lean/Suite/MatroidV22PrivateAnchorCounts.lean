import Suite.MatroidV10PrivateHeavyBudget
import Suite.MatroidV22PrivateNearSlack

open scoped BigOperators
namespace MatroidBounds
noncomputable section
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Each counted outside slot for a fixed pair of monomials lies in
their intersection; a common bucket supplies an extra intersection
on the anchor that is not counted. -/
theorem private_outside_anchor_pair_count
    (ed : E → Finset V) (f a b : E) (W : Finset V) (bucket : V → E → V)
    (hBucket : ∀ v∈W,v∉ed f → (v∈ed a → bucket v a∈ed a ∩ ed f) ∧ (v∈ed b → bucket v b∈ed b ∩ ed f)) :
    ((W.filter (fun v => v∉ed f ∧ v∈ed a ∧ v∈ed b ∧ bucket v a=bucket v b)).card:ℝ)
      ≤ ((ed a∩ed b).card:ℝ)-1 ∨ Disjoint (ed a) (ed b) := by
  classical
  let T := W.filter (fun v => v∉ed f ∧ v∈ed a ∧ v∈ed b ∧ bucket v a=bucket v b)
  by_cases hEmpty : T.Nonempty
  · obtain ⟨v,hv⟩ := hEmpty
    obtain ⟨hvW,hvF,hvA,hvB,hEq⟩ := Finset.mem_filter.mp hv
    let c := bucket v a
    have ha := Finset.mem_inter.mp ((hBucket v hvW hvF).1 hvA)
    have hb := Finset.mem_inter.mp ((hBucket v hvW hvF).2 hvB)
    have hC : c∈ed a∩ed b := Finset.mem_inter.mpr ⟨ha.1,by change bucket v a∈ed b; rw [hEq]; exact hb.1⟩
    have hNot : c∉T := fun hm => (Finset.mem_filter.mp hm).2.1 ha.2
    have hSub : insert c T⊆ed a∩ed b := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl|hd
      · exact hC
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hd).2.2.1,(Finset.mem_filter.mp hd).2.2.2.1⟩
    have hh := Finset.card_le_card hSub
    rw [Finset.card_insert_of_not_mem hNot] at hh
    apply Or.inl
    have hh' : (T.card:ℝ)+1≤(ed a∩ed b).card := by exact_mod_cast hh
    linarith
  · by_cases hDis : Disjoint (ed a) (ed b)
    · exact Or.inr hDis
    · apply Or.inl
      have hOne : 1≤(ed a∩ed b).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (by simpa [Finset.disjoint_iff_inter_eq_empty] using hDis))
      change (T.card:ℝ)≤_ 
      rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty]
      simp only [Finset.card_empty, Nat.cast_zero, sub_nonneg]
      exact_mod_cast hOne

/-- A genuine k-partite anchor leaves at most k-1 possible intersection
choices for any external slot: the anchor's slot of the same color is
incompatible. -/
theorem private_anchor_excluding_color_choices
    (ed : E → Finset V) (color : V → C) (f a : E) (v : V)
    (hF : Set.InjOn color (↑(ed f) : Set V))
    (hA : Set.InjOn color (↑(ed a) : Set V))
    (hCover : ∃ u∈ed f,color u=color v)
    (hv : v∉ed f) (hVA : v∈ed a) :
    (ed a∩ed f)⊆(ed f).filter (fun u => color u≠color v) ∧
      ((ed f).filter (fun u => color u≠color v)).card + 1=(ed f).card := by
  classical
  obtain ⟨u,hu,hUv⟩ := hCover
  have hFilter : (ed f).filter (fun o => color o≠color v)=(ed f).erase u := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hf,hn⟩
      exact ⟨fun e => hn (e.symm ▸ hUv),hf⟩
    · rintro ⟨hn,hf⟩
      exact ⟨hf,fun he => hn (hF hf hu (he.trans hUv.symm))⟩
  refine ⟨?_,?_⟩
  · intro o ho
    obtain ⟨ha,hf⟩ := Finset.mem_inter.mp ho
    exact Finset.mem_filter.mpr ⟨hf,fun h => hv ((hA ha hVA h) ▸ hf)⟩
  · rw [hFilter,Finset.card_erase_of_mem hu]
    have hPos := Finset.card_pos.mpr ⟨u,hu⟩
    omega

#print axioms private_outside_anchor_pair_count
#print axioms private_anchor_excluding_color_choices
end
end MatroidBounds
