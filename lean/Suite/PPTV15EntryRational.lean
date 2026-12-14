import Suite.PPTV15RationalBasesCompletion

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

def CoeffRat (x : ℂ) : Prop := ∃ q : ℚ, (q:ℂ)=x

theorem coeffRat_zero : CoeffRat 0 := ⟨0, by simp⟩
theorem coeffRat_one : CoeffRat 1 := ⟨1, by simp⟩
theorem coeffRat_add {x y : ℂ} (hx : CoeffRat x) (hy : CoeffRat y) : CoeffRat (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp⟩
theorem coeffRat_sub {x y : ℂ} (hx : CoeffRat x) (hy : CoeffRat y) : CoeffRat (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by simp⟩
theorem coeffRat_mul {x y : ℂ} (hx : CoeffRat x) (hy : CoeffRat y) : CoeffRat (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp⟩
theorem coeffRat_star {x : ℂ} (hx : CoeffRat x) : CoeffRat (star x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a,by simp⟩
theorem coeffRat_finset_sum {I : Type} (s : Finset I) (f : I→ℂ)
    (h : ∀ i∈s, CoeffRat (f i)) : CoeffRat (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffRat_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact coeffRat_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem coeffRat_finset_prod {I : Type} (s : Finset I) (f : I→ℂ)
    (h : ∀ i∈s, CoeffRat (f i)) : CoeffRat (∏ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffRat_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact coeffRat_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def EntryRat {D : Type} (X : Matrix D D ℂ) : Prop := ∀ i j, CoeffRat (X i j)

theorem entryRat_add {D : Type} {X Y : Matrix D D ℂ} (hx : EntryRat X) (hy : EntryRat Y) :
    EntryRat (X+Y) := fun i j => coeffRat_add (hx i j) (hy i j)
theorem entryRat_smul {D : Type} {X : Matrix D D ℂ} {r : ℂ}
    (hx : EntryRat X) (hr : CoeffRat r) : EntryRat (r•X) :=
  fun i j => coeffRat_mul hr (hx i j)
theorem entryRat_conjTranspose {D : Type} {X : Matrix D D ℂ} (hx : EntryRat X) :
    EntryRat Xᴴ := fun i j => coeffRat_star (hx j i)
theorem entryRat_sum {F D : Type} (s : Finset F) (X : F→Matrix D D ℂ)
    (h : ∀ i∈s, EntryRat (X i)) : EntryRat (∑ i∈s,X i) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact coeffRat_finset_sum s _ (fun k hk => h k hk i j)
theorem entryRat_symmetricPart {D : Type} {X : Matrix D D ℂ} (hx : EntryRat X) :
    EntryRat (symmetricPart X) :=
  entryRat_smul (entryRat_add hx (entryRat_conjTranspose hx)) ⟨1/2,by norm_num⟩

theorem entryRat_real {D : Type} {X : Matrix D D ℂ} (h : EntryRat X) : EntryReal X := by
  intro i j
  obtain ⟨q,hq⟩ := h i j
  rw [← hq]
  simp

theorem entryRat_exists_matrix {D : Type} (X : Matrix D D ℂ) (h : EntryRat X) :
    ∃ Y : Matrix D D ℚ, cplxRat Y=X := by
  classical
  refine ⟨fun i j => Classical.choose (h i j),?_⟩
  ext i j
  exact Classical.choose_spec (h i j)

#print axioms entryRat_exists_matrix
end
end LeanSuite.PPTSlot
