import Suite.FranklV10PartitionRelabel
import Suite.FranklV10RowGrid

namespace FranklV10WeightedRow
open Finset Real FranklThreshold FranklV10RowGrid FranklPivotAssembly
  FranklV10WeightedField FranklV10PartitionRelabel
open scoped Classical
noncomputable section

variable {X Y P : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq P]

theorem partition_congr_field (S : Finset X) (profile : X→P) (f g : X→ℝ)
    (he : ∀ x∈S,f x=g x) : partition S profile f=partition S profile g := by
  unfold partition
  apply sum_congr rfl
  intro p _
  unfold profileWeight
  split_ifs with h
  · congr 1
    apply le_antisymm
    · exact sup'_mono_fun (fun x hx => (he x (mem_filter.mp hx).1).le)
    · exact sup'_mono_fun (fun x hx => (he x (mem_filter.mp hx).1).ge)
  · rfl

theorem partition_image (S : Finset X) (g : X→Y) (p : Y→P) (f : Y→ℝ) :
    partition (S.image g) p f = partition S (p∘g) (f∘g) := by
  unfold partition
  rw [image_image]
  apply sum_congr rfl
  intro q _
  unfold profileWeight
  have he : (S.image g).filter (fun y => p y=q) = (S.filter (fun x => (p∘g) x=q)).image g := by
    ext y
    constructor
    · rintro hy
      obtain ⟨hmem,hp⟩ := mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hp⟩)
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  rw [he]
  by_cases hh : (S.filter (fun x => (p∘g) x=q)).Nonempty
  · rw [dif_pos (hh.image _),dif_pos hh,sup'_image]
  · rw [dif_neg (by simpa using hh),dif_neg hh]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact max-weight profile partition under real pivot projection and
clipping. Restoring the removed coordinate also restores the field. -/
theorem weighted_row_restriction (Q : Finset (V→ℕ)) (b : V→ℕ) (i : V) (h : ℕ)
    (hh : h+1≤b i) (f : (V→ℕ)→ℝ) :
    partition (row (grid b) i h) (answers Q) f =
      partition (grid (rowDims b i)) (answers (rowQueries Q h i b))
        (fun x => f (Function.update x i (h+1))) := by
  let S := row (grid b) i h
  let A := Q.filter (fun e => h+1≤e i)
  let g := project i
  let p := answers (rowQueries Q h i b)
  let clip := fun e j => min (g e j) (rowDims b i j)
  have hQ : rowQueries Q h i b=A.image clip := rfl
  have hrel (x : V→ℕ) (hx : x∈S) (e : V→ℕ) (he : e∈A) :
      x≤e ↔ g x≤clip e := by
    have hv := mem_grid.mp (mem_filter.mp hx).1
    have hix := (mem_filter.mp hx).2
    have hie := (mem_filter.mp he).2
    constructor
    · intro hd j
      by_cases hj : j=i
      · subst j; simp [g,clip,project,rowDims]
      · simpa [clip,g,project,rowDims,Function.update_of_ne hj] using le_min (hd j) (hv j).2
    · intro hd j
      by_cases hj : j=i
      · subst j; simpa [hix] using hie
      · have hh' := hd j
        simp [clip,g,project,rowDims,Function.update_of_ne hj] at hh'
        exact hh'.1
  have hNew (x : V→ℕ) (hx : x∈S) (e : V→ℕ) (he : e∈A) :
      clip e∈p (g x) ↔ e∈answers Q x := by
    unfold p answers
    rw [mem_filter,mem_filter]
    have hcl : clip e∈rowQueries Q h i b := by rw [hQ]; exact mem_image_of_mem _ he
    have heQ := (mem_filter.mp he).1
    simp [hcl,heQ,hrel x hx e he]
  have hRelabel : partition S (answers Q) f = partition S (p∘g) f := by
    apply partition_relabel
    intro x hx y hy
    constructor
    · intro he
      ext t
      by_cases ht : t∈rowQueries Q h i b
      · rw [hQ] at ht
        obtain ⟨e,he',rfl⟩ := mem_image.mp ht
        change clip e∈p (g x) ↔ clip e∈p (g y)
        rw [hNew x hx e he',hNew y hy e he',he]
      · have h₁ : t∉p (g x) := fun h => ht ((mem_filter.mp h).1)
        have h₂ : t∉p (g y) := fun h => ht ((mem_filter.mp h).1)
        simpa using iff_of_false h₁ h₂
    · intro he
      ext e
      by_cases ht : e∈A
      · rw [← hNew x hx e ht,← hNew y hy e ht]
        exact Iff.of_eq (congrArg (fun q => clip e∈q) he)
      · have hnot (v : V→ℕ) (hv : v∈S) : e∉answers Q v := by
          intro h
          obtain ⟨heq,hev⟩ := mem_filter.mp h
          have hh' := hev i
          have hvi := (mem_filter.mp hv).2
          exact ht (mem_filter.mpr ⟨heq,hvi ▸ hh'⟩)
        simp [hnot x hx,hnot y hy]
  rw [hRelabel,← row_projection_grid _ _ _ hh]
  rw [partition_image]
  apply partition_congr_field
  intro x hx
  apply congrArg f
  ext j
  by_cases hj : j=i
  · subst j
    simpa using (mem_filter.mp hx).2
  · simp [g,project,Function.update_of_ne hj]

end
end FranklV10WeightedRow
#print axioms FranklV10WeightedRow.weighted_row_restriction
