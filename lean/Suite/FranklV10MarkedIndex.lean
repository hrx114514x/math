import Suite.FranklV10Reduction
import Mathlib.Data.Finset.Sort

namespace FranklV10MarkedIndex
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax FranklV10Minimal
open scoped Classical
noncomputable section

/-- A contiguous prefix of length M, with final row included as sentinel.
The earlier marked rows are exactly the indices with unit coefficient. -/
def marked (M : ℕ) (c : ℕ → ℝ) : Finset ℕ :=
  (range M).filter (fun j => j = M-1 ∨ c j=1)

def rows (M : ℕ) (c : ℕ → ℝ) := (marked M c).card

def mark (M : ℕ) (c : ℕ → ℝ) (a : ℕ) : ℕ :=
  if h : a < rows M c then (marked M c).orderEmbOfFin rfl ⟨a,h⟩ else M-1

def gap (M : ℕ) (c : ℕ → ℝ) (a : ℕ) : ℕ :=
  if a=0 then mark M c 0 else mark M c a - mark M c (a-1) - 1

theorem mark_mem {M : ℕ} {c : ℕ → ℝ} {a : ℕ} (ha : a < rows M c) :
    mark M c a ∈ marked M c := by
  simp only [mark,dif_pos ha]
  exact orderEmbOfFin_mem _ _ _

theorem mark_range {M : ℕ} {c : ℕ → ℝ} {a : ℕ} (ha : a < rows M c) :
    mark M c a < M := mem_range.mp (mem_filter.mp (mark_mem ha)).1

theorem mark_lt {M : ℕ} {c : ℕ → ℝ} {a b : ℕ} (hab : a<b) (hb : b < rows M c) :
    mark M c a < mark M c b := by
  rw [mark,dif_pos (hab.trans hb),mark,dif_pos hb]
  exact (marked M c).orderEmbOfFin rfl |>.strictMono (show (⟨a,hab.trans hb⟩ : Fin _) < ⟨b,hb⟩ from hab)

theorem mark_surj {M : ℕ} {c : ℕ → ℝ} {j : ℕ} (hj : j ∈ marked M c) :
    ∃ a < rows M c, mark M c a=j := by
  have hw : j ∈ Set.range ((marked M c).orderEmbOfFin (rfl : (marked M c).card=rows M c)) := by
    rw [range_orderEmbOfFin]; exact hj
  obtain ⟨⟨a,ha⟩,he⟩ := hw
  have ha' : a<rows M c := ha
  exact ⟨a,ha',by rw [mark,dif_pos ha']; exact he⟩

theorem rows_pos {M : ℕ} {c : ℕ → ℝ} (hM : 0<M) : 0 < rows M c := by
  apply card_pos.mpr
  exact ⟨M-1,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩⟩

theorem mark_last {M : ℕ} {c : ℕ → ℝ} (hM : 0<M) :
    mark M c (rows M c-1) = M-1 := by
  have hp := rows_pos (c := c) hM
  have hr : rows M c-1 < rows M c := by omega
  obtain ⟨a,ha,he⟩ := mark_surj (M := M) (c := c)
    (mem_filter.mpr ⟨mem_range.mpr (show M-1<M by omega),Or.inl rfl⟩)
  by_cases h : a=rows M c-1
  · simpa [h] using he
  · have hlt := mark_lt (show a<rows M c-1 by omega) hr
    have hm := mark_range hr
    rw [he] at hlt
    omega

theorem mark_coeff_one {M : ℕ} {c : ℕ → ℝ} {a : ℕ} (ha : a<rows M c-1) :
    c (mark M c a)=1 := by
  have hr : a<rows M c := by omega
  rcases (mem_filter.mp (mark_mem hr)).2 with hh | hh
  · have hlt := mark_lt ha (show rows M c-1<rows M c by omega)
    have hM : 0<M := by have := mark_range hr; omega
    rw [mark_last hM,hh] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact hh

/-- Position = its ordinal among marks plus the number of skipped rows. -/
theorem mark_eq_ordinal_gap {M : ℕ} {c : ℕ → ℝ} {a : ℕ} (ha : a<rows M c) :
    mark M c a = a + ∑ b ∈ range (a+1), gap M c b := by
  induction a with
  | zero => simp [gap]
  | succ a ih =>
    have hap : a<rows M c := by omega
    have hlt := mark_lt (show a<a+1 by omega) ha
    have hh := ih hap
    rw [sum_range_succ]
    have hg : gap M c (a+1) = mark M c (a+1)-mark M c a-1 := by simp [gap]
    rw [hg,show (∑ b ∈ range (a+1), gap M c b) = mark M c a-a by omega]
    omega

theorem total_gap {M : ℕ} {c : ℕ → ℝ} (hM : 0<M) :
    rows M c + ∑ a ∈ range (rows M c), gap M c a = M := by
  have hp := rows_pos (c := c) hM
  have h := mark_eq_ordinal_gap (M := M) (c := c) (show rows M c-1<rows M c by omega)
  rw [mark_last hM,show rows M c-1+1=rows M c by omega] at h
  omega

theorem mark_first_zero {M : ℕ} {c : ℕ → ℝ} (hM : 0<M) (hc : c 0=1) :
    mark M c 0=0 := by
  obtain ⟨a,ha,he⟩ := mark_surj (M := M) (c := c)
    (mem_filter.mpr ⟨mem_range.mpr hM,Or.inr hc⟩)
  by_cases h : a=0
  · simpa [h] using he
  · have hlt := mark_lt (show 0<a by omega) ha
    rw [he] at hlt
    exact (Nat.not_lt_zero _ hlt).elim

theorem gap_nonempty_filtration {M n : ℕ} {x c : ℕ → ℝ}
    (hM : 0<M) (hMn : M≤n) (hf : Feasible n x c)
    {a j : ℕ} (ha : 0<a) (har : a<rows M c)
    (hfirst : mark M c (a-1) < j) (hlast : j < mark M c a) :
    x j ≤ 1/((a:ℝ)+1) := by
  have hJ : j<n := (hlast.trans (mark_range har)).trans_le hMn
  let R := (range a).image (mark M c)
  have hsub : R ⊆ range j := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    have hb' := mem_range.mp hb
    apply mem_range.mpr
    apply lt_of_le_of_lt _ hfirst
    by_cases h : b=a-1
    · simp [h]
    · exact (mark_lt (show b<a-1 by omega) (show a-1<rows M c by omega)).le
  have hR : R.card = a := by
    dsimp [R]
    rw [card_image_of_injOn,card_range]
    intro b hb d hd he
    have hb' := mem_range.mp hb
    have hd' := mem_range.mp hd
    by_contra hh
    rcases lt_or_gt_of_ne hh with h | h
    · exact (mark_lt h (hd'.trans har)).ne he
    · exact (mark_lt h (hb'.trans har)).ne he.symm
  have hbound : (a:ℝ)*x j ≤ ∑ i ∈ R, (c i*x i) := by
    calc
      _ = ∑ _ ∈ R, x j := by simp [hR,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
        have hb' := mem_range.mp hb
        rw [mark_coeff_one (show b<rows M c-1 by omega),one_mul]
        exact hf.2.1 (mem_range.mp (hsub (mem_image_of_mem _ hb))).le
  have hnon : ∀ i ∈ range j, 0≤c i*x i := by
    intro i hi
    have hh := mem_range.mp hi
    exact mul_nonneg
      (hf.2.2.1 i (by omega)).1 (hf.1 i (by omega)).le
  have hfull := hbound.trans (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnon i hi))
  have hbudget := hf.2.2.2 j hJ
  unfold budget at hbudget
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

end
end FranklV10MarkedIndex
#print axioms FranklV10MarkedIndex.mark_eq_ordinal_gap
#print axioms FranklV10MarkedIndex.gap_nonempty_filtration
