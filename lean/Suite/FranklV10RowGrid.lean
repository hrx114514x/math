import Suite.FranklQueryRestriction
import Suite.FranklPivotClipping
import Suite.FranklIndependentQueries
import Mathlib.Data.Fintype.Pi

namespace FranklV10RowGrid
open Finset Real FranklThreshold FranklIndependentQueries FranklPivotAssembly
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def grid (m : V → ℕ) : Finset (V → ℕ) := Fintype.piFinset (fun j => Icc 1 (m j))
def rowDims (m : V → ℕ) (i : V) := Function.update m i 1
def project (i : V) (e : V → ℕ) := Function.update e i 1
def rowQueries (Q : Finset (V → ℕ)) (h : ℕ) (i : V) (b : V → ℕ) :=
  (Q.filter (fun e => h+1≤e i)).image (fun e j => min (project i e j) (rowDims b i j))

theorem mem_grid {m x : V → ℕ} : x ∈ grid m ↔ admissible m x := by
  simp [grid,Fintype.mem_piFinset,admissible]

theorem row_projection_grid (b : V → ℕ) (i : V) (h : ℕ) (hh : h+1≤b i) :
    (row (grid b) i h).image (project i) = grid (rowDims b i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have hg := mem_grid.mp (mem_filter.mp hv).1
    apply mem_grid.mpr
    intro j
    by_cases hj : j=i
    · subst j; simp [project,rowDims]
    · simpa [project,rowDims,Function.update_of_ne hj] using hg j
  · intro hx
    have hg := mem_grid.mp hx
    let v := Function.update x i (h+1)
    have hv : admissible b v := by
      intro j
      by_cases hj : j=i
      · subst j; simp [v,hh]
      · simpa [v,rowDims,Function.update_of_ne hj] using hg j
    apply mem_image.mpr
    refine ⟨v,mem_filter.mpr ⟨mem_grid.mpr hv,by simp [v]⟩,?_⟩
    ext j
    by_cases hj : j=i
    · subst j
      have h₁ : x i=1 := le_antisymm (by simpa [rowDims] using (hg i).2) (hg i).1
      simp [project,h₁]
    · simp [v,project,Function.update_of_ne hj]

theorem row_queries_admissible {m b : V → ℕ} {Q : Finset (V → ℕ)} {h : ℕ} {i : V}
    (hQ : ∀ e∈Q, admissible m e) (hb : ∀ j,1≤b j) :
    ∀ e∈rowQueries Q h i b, admissible (rowDims b i) e := by
  intro g hg
  obtain ⟨e,he,rfl⟩ := mem_image.mp hg
  have hA := hQ e (mem_filter.mp he).1
  intro j
  refine ⟨le_min ?_ ?_,min_le_right _ _⟩
  · by_cases hj : j=i
    · subst j; simp [project]
    · simpa [project,Function.update_of_ne hj] using (hA j).1
  · by_cases hj : j=i
    · subst j; simp [rowDims]
    · simpa [rowDims,Function.update_of_ne hj] using hb j

theorem row_profile_eq (Q : Finset (V → ℕ)) (b : V → ℕ) (i : V) (h : ℕ)
    (hh : h+1≤b i) :
    (((row (grid b) i h).image (answers Q)).card) =
      (((grid (rowDims b i)).image (answers (rowQueries Q h i b))).card) := by
  have h₁ := FranklQueryRestriction.row_restrict_profiles Q (grid b) i h
  change (((row (grid b) i h).image (answers Q)).card) =
    ((((row (grid b) i h).image (project i)).image
      (answers ((Q.filter (fun e => h+1≤e i)).image (project i)))).card) at h₁
  rw [row_projection_grid _ _ _ hh] at h₁
  rw [h₁,FranklQueryRestriction.clipped_queries_profile_count
    ((Q.filter (fun e => h+1≤e i)).image (project i)) (grid (rowDims b i)) (rowDims b i)
    (fun x hx j => (mem_grid.mp hx j).2)]
  simp [rowQueries,image_image,Function.comp_def]

theorem distinguished_eq_row {m b : V → ℕ} {i : V} {w : ℕ → (V → ℕ)}
    {s : Finset ℕ} {h : ℕ} (hs : h∈s) (hb : b = w h) (hm : b≤m) :
    distinguished (grid m) i w s h = row (grid b) i h := by
  rw [distinguished,if_pos hs,← hb]
  ext x
  simp only [row,mem_filter,mem_grid]
  constructor
  · rintro ⟨⟨hx,hi⟩,hxb⟩
    exact ⟨fun j => ⟨(hx j).1,hxb j⟩,hi⟩
  · rintro ⟨hx,hi⟩
    exact ⟨⟨fun j => ⟨(hx j).1,(hx j).2.trans (hm j)⟩,hi⟩,fun j => (hx j).2⟩

theorem rowDim_pos (b : V → ℕ) (i : V) (hb : ∀ j,1≤b j) : ∀ j,1≤rowDims b i j := by
  intro j
  by_cases h : j=i
  · subst j; simp [rowDims]
  · simpa [rowDims,Function.update_of_ne h] using hb j

theorem rowDim_le {b m : V → ℕ} (i : V) (h : b≤m) : rowDims b i ≤ rowDims m i := by
  intro j
  by_cases hj : j=i
  · subst j; simp [rowDims]
  · simpa [rowDims,Function.update_of_ne hj] using h j

theorem proper_heads_decrease {b m : V → ℕ} {i : V} (hm : 1<m i) (hb : b≤m) :
    (univ.filter (fun j => 1 < rowDims b i j)).card < (univ.filter (fun j => 1<m j)).card := by
  let P := univ.filter (fun j => 1 < rowDims b i j)
  let U := univ.filter (fun j => 1 < m j)
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro j hj
    have hj' := (mem_filter.mp hj).2
    by_cases h : j=i
    · subst j; simp [rowDims] at hj'
    · rw [rowDims,Function.update_of_ne h] at hj'
      exact mem_filter.mpr ⟨mem_univ _,hj'.trans_le (hb j)⟩
  · intro h
    have h₁ : i∈U := mem_filter.mpr ⟨mem_univ _,hm⟩
    change P=U at h
    rw [← h] at h₁
    have hh := (mem_filter.mp h₁).2
    simp [rowDims] at hh

theorem witness_le_maximal {Q : Finset (V → ℕ)} {m e : V → ℕ} {j : V} {k : ℕ}
    (he : e∈Q) (hk : e j=k) :
    visibility m j e ≤ maximalVisibility Q m j k := by
  have hh : e∈Q.filter (fun g => g j=k) := mem_filter.mpr ⟨he,hk⟩
  have hn : (Q.filter (fun e => e j=k)).Nonempty := ⟨e,hh⟩
  unfold maximalVisibility
  rw [dif_pos hn]
  exact le_sup' _ hh

/-- Every actual surviving original witness pays its conditional visibility
after removing the pivot and clipping queries to the shortened row box. -/
theorem row_witness_lower {Q : Finset (V → ℕ)} {m b e : V → ℕ} {i j : V} {h k : ℕ}
    (hb : ∀ l,1≤b l) (hbm : b≤m) (he : e∈Q) (hem : admissible m e)
    (hj : j≠i) (hact : h+1≤e i) (hk : e j=k) (hs : k < b j) :
    visibility (rowDims m i) j (project i e) ≤
      maximalVisibility (rowQueries Q h i b) (rowDims b i) j k := by
  let g := fun l => min (project i e l) (rowDims b i l)
  have hg : g∈rowQueries Q h i b := mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hact⟩,rfl⟩
  have hgj : g j=k := by
    simp [g,project,rowDims,Function.update_of_ne hj,hk,min_eq_left hs.le]
  have hPe : project i e ≤ rowDims m i := by
    intro l
    by_cases hl : l=i
    · subst l; simp [project,rowDims]
    · simpa [project,rowDims,Function.update_of_ne hl] using (hem l).2
  exact (visibility_clipping (rowDims m i) (rowDims b i) (project i e)
    (rowDim_pos b i hb) (rowDim_le i hbm) hPe j).trans (witness_le_maximal hg hgj)

end
end FranklV10RowGrid
#print axioms FranklV10RowGrid.row_profile_eq
#print axioms FranklV10RowGrid.proper_heads_decrease
#print axioms FranklV10RowGrid.row_witness_lower
