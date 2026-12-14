import Suite.MatroidV22SparseEqualityRigidity

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {F C V J : Type} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
  [DecidableEq V] [DecidableEq J]

/-- Corollary 7's product-fiber obstruction: in the checked equality
geometry two distinct copy lines cannot agree in two colors. -/
theorem sparse_mixed_equality_forbids_two_slot_agreements
    (G : Finset J) (A : J→Finset F) (s : C→F→V) (col : V→C)
    (hcol : ∀ c a,col (s c a)=c)
    (hCover : Finset.univ=G.biUnion A)
    (hDis : Set.PairwiseDisjoint (↑G : Set J)
      (fun g => (A g).biUnion (fun a => Finset.univ.image (fun c => s c a))))
    (hMeet : ∀ g∈G,∀ a∈A g,∀ b∈A g,
      (Finset.univ.image (fun c => s c a))≠(Finset.univ.image (fun c => s c b)) →
        ((Finset.univ.image (fun c => s c a))∩(Finset.univ.image (fun c => s c b))).card=1)
    (a b : F) (i j l : C) (hij : i≠j) (hi : s i a=s i b) (hj : s j a=s j b) :
    s l a=s l b := by
  classical
  let ed (f : F) := (Finset.univ : Finset C).image (fun c => s c f)
  have hmem (c : C) (f : F) : s c f∈ed f := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hI : s i a∈ed a∩ed b := Finset.mem_inter.mpr ⟨hmem _ _,hi ▸ hmem i b⟩
  have hJ : s j a∈ed a∩ed b := Finset.mem_inter.mpr ⟨hmem _ _,hj ▸ hmem j b⟩
  have ha : a∈G.biUnion A := by rw [← hCover]; exact Finset.mem_univ _
  have hb : b∈G.biUnion A := by rw [← hCover]; exact Finset.mem_univ _
  obtain ⟨g,hg,hga⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨g',hg',hgb⟩ := Finset.mem_biUnion.mp hb
  have hEq : g=g' := by
    by_contra h
    have hD := hDis hg hg' h
    exact Finset.disjoint_left.mp hD
      (Finset.mem_biUnion.mpr ⟨a,hga,(Finset.mem_inter.mp hI).1⟩)
      (Finset.mem_biUnion.mpr ⟨b,hgb,(Finset.mem_inter.mp hI).2⟩)
  subst g'
  have he : ed a=ed b := by
    by_contra hn
    have hC := hMeet g hg a hga b hgb hn
    have hh : (ed a∩ed b).card≤1 := le_of_eq hC
    have h := Finset.card_le_one.mp hh _ hI _ hJ
    exact hij (by simpa only [hcol] using congrArg col h)
  have hl := hmem l a
  rw [he] at hl
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hl
  have hkl : k=l := by simpa only [hcol] using congrArg col hk
  exact hkl ▸ hk.symm

#print axioms sparse_mixed_equality_forbids_two_slot_agreements
end
end MatroidBounds
