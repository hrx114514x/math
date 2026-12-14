import Suite.FranklV10RowGrid
import Suite.FranklV10WeightedField

namespace FranklV10GridAverage
open Finset Real FranklThreshold FranklV10RowGrid FranklPivotAssembly FranklV10WeightedField
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def mean (m : V→ℕ) (f : (V→ℕ)→ℝ) :=
  (∑ x ∈ grid m,f x)/((grid m).card:ℝ)

def meanRow (m : V→ℕ) (i : V) (f : (V→ℕ)→ℝ) (h : ℕ) :=
  mean (rowDims m i) (fun x => f (Function.update x i (h+1)))

theorem grid_pos (m : V→ℕ) (hm : ∀ i,1≤m i) : 0<(grid m).card := by
  exact card_pos.mpr ⟨(fun _ => 1),mem_grid.mpr (fun j => ⟨le_rfl,hm j⟩)⟩

theorem actual_row_sum (m : V→ℕ) (i : V) (h : ℕ) (hh : h+1≤m i) (f : (V→ℕ)→ℝ) :
    (∑ x ∈ row (grid m) i h,f x) =
      ∑ x ∈ grid (rowDims m i),f (Function.update x i (h+1)) := by
  rw [← row_projection_grid _ _ _ hh]
  have hinj : Set.InjOn (project i) (row (grid m) i h) := by
    intro x hx y hy he
    ext j
    by_cases hj : j=i
    · subst j
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · have hh := congrFun he j
      simpa [project,Function.update_of_ne hj] using hh
  rw [sum_image hinj]
  apply sum_congr rfl
  intro x hx
  congr 1
  ext j
  by_cases hj : j=i
  · subst j
    simpa using (mem_filter.mp hx).2
  · simp [project,Function.update_of_ne hj]

theorem actual_row_card (m : V→ℕ) (i : V) (h : ℕ) (hh : h+1≤m i) :
    (row (grid m) i h).card=(grid (rowDims m i)).card := by
  have h := actual_row_sum m i h hh (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem grid_partition_rows (m : V→ℕ) (i : V) :
    grid m = (range (m i)).biUnion (row (grid m) i) := by
  ext x
  rw [mem_biUnion]
  constructor
  · intro hx
    obtain ⟨h₁,h₂⟩ := mem_grid.mp hx i
    exact ⟨x i-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,by omega⟩⟩
  · rintro ⟨h,_,hh⟩
    exact (mem_filter.mp hh).1

theorem grid_row_disjoint (m : V→ℕ) (i : V) :
    ((range (m i):Finset ℕ) : Set ℕ).PairwiseDisjoint (row (grid m) i) := by
  intro j hj k hk hjk
  change Disjoint (row (grid m) i j) (row (grid m) i k)
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hjk (by have h₁ := (mem_filter.mp hx).2; have h₂ := (mem_filter.mp hy).2; omega)

theorem grid_card_rows (m : V→ℕ) (i : V) : (grid m).card = m i*(grid (rowDims m i)).card := by
  have h := card_biUnion (grid_row_disjoint m i)
  rw [← grid_partition_rows] at h
  rw [h]
  have he : (∑ j ∈ range (m i),(row (grid m) i j).card) =
    ∑ _ ∈ range (m i),(grid (rowDims m i)).card := by
    apply sum_congr rfl
    intro j hj
    exact actual_row_card _ _ _ (Nat.succ_le_of_lt (mem_range.mp hj))
  rw [he]
  simp [nsmul_eq_mul]

/-- Exact uniform law decomposition by pivot row. -/
theorem mean_eq_row_mean (m : V→ℕ) (i : V) (f : (V→ℕ)→ℝ) (hm : ∀ j,1≤m j) :
    mean m f = (∑ j ∈ range (m i),meanRow m i f j)/(m i:ℝ) := by
  have hC := grid_card_rows m i
  have hS : (∑ x ∈ grid m,f x) = ∑ j ∈ range (m i),∑ x ∈ row (grid m) i j,f x := by
    conv_lhs => arg 1; rw [grid_partition_rows m i]
    rw [sum_biUnion (grid_row_disjoint m i)]
  have hR : (∑ j ∈ range (m i),∑ x ∈ row (grid m) i j,f x) =
      ∑ j ∈ range (m i),∑ x ∈ grid (rowDims m i),f (Function.update x i (j+1)) := by
    apply sum_congr rfl; intro j hj
    exact actual_row_sum _ _ _ (Nat.succ_le_of_lt (mem_range.mp hj)) _
  unfold meanRow mean
  rw [hS,hR,hC,Nat.cast_mul,← sum_div]
  ring

theorem row_mean_antitone (m : V→ℕ) (i : V) (f : (V→ℕ)→ℝ) (hf : Antitone f) :
    Antitone (meanRow m i f) := by
  intro j k hjk
  unfold meanRow mean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  apply hf
  intro l
  by_cases hl : l=i
  · subst l; simpa using Nat.succ_le_succ hjk
  · simp [Function.update_of_ne hl]

theorem mean_shorten_one (m : V→ℕ) (i : V) (b : ℕ) (f : (V→ℕ)→ℝ)
    (hm : ∀ j,1≤m j) (hb : 1≤b) (hbm : b≤m i) (hf : Antitone f) :
    mean m f ≤ mean (Function.update m i b) f := by
  have hnew (j : V) : 1≤Function.update m i b j := by
    by_cases h : j=i
    · subst j; simpa using hb
    · simpa [Function.update_of_ne h] using hm j
  rw [mean_eq_row_mean _ i _ hm,mean_eq_row_mean _ i _ hnew]
  have he : rowDims (Function.update m i b) i=rowDims m i := by
    ext j
    by_cases hj : j=i
    · subst j; simp [rowDims]
    · simp [rowDims,Function.update_of_ne hj]
  have hR : meanRow (Function.update m i b) i f=meanRow m i f := by
    funext j
    unfold meanRow
    rw [he]
  rw [hR,Function.update_self]
  exact antitone_uniform_prefix_average (meanRow m i f) (row_mean_antitone _ _ _ hf) b (m i)
    (by omega) hbm

/-- Shortening every range of a finite product grid increases the uniform
mean of an antitone external field. -/
theorem mean_shorten_grid (m b : V→ℕ) (f : (V→ℕ)→ℝ)
    (hb : ∀ j,1≤b j) (hbm : b≤m) (hf : Antitone f) :
    mean m f ≤ mean b f := by
  let mixed (S : Finset V) (j : V) := if j∈S then b j else m j
  have hm : ∀ j,1≤m j := fun j => (hb j).trans (hbm j)
  have h (S : Finset V) : mean m f ≤ mean (mixed S) f := by
    induction S using Finset.induction_on with
    | empty => simp [mixed]
    | @insert i S hi ih =>
      have he : mixed (insert i S) = Function.update (mixed S) i (b i) := by
        ext j
        by_cases hj : j=i
        · subst j; simp [mixed]
        · simp [mixed,hj,Function.update_of_ne hj]
      rw [he]
      apply ih.trans
      apply mean_shorten_one _ _ _ _
      · intro j
        by_cases hj : j∈S <;> simp [mixed,hj,hb j,hm j]
      · exact hb i
      · simpa [mixed,hi] using hbm i
      · exact hf
  simpa [mixed] using h univ

end
end FranklV10GridAverage
#print axioms FranklV10GridAverage.mean_eq_row_mean
#print axioms FranklV10GridAverage.mean_shorten_grid
