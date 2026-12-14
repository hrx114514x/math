import Suite.FranklV10MarkedIndex

namespace FranklV10MarkedBudget
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax FranklV10Minimal FranklV10MarkedIndex
open scoped Classical
noncomputable section

theorem mark_injOn_range {M : ℕ} {c : ℕ → ℝ} {a : ℕ} (ha : a≤rows M c) :
    Set.InjOn (mark M c) (range a) := by
  intro b hb d hd he
  have hb' := (mem_range.mp hb).trans_le ha
  have hd' := (mem_range.mp hd).trans_le ha
  by_cases h : b=d
  · exact h
  · rcases lt_or_gt_of_ne h with h | h
    · exact ((mark_lt h hd').ne he).elim
    · exact ((mark_lt h hb').ne he.symm).elim

theorem weighted_mark_prefix {M : ℕ} {x c : ℕ → ℝ}
    (hbin : ∀ j<M-1, c j=0 ∨ c j=1)
    {a : ℕ} (ha : a<rows M c) :
    ∑ j ∈ range (mark M c a), c j*x j = ∑ b ∈ range a,x (mark M c b) := by
  let R := (range a).image (mark M c)
  have hsub : R ⊆ range (mark M c a) := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (mark_lt (mem_range.mp hb) ha)
  have heq : (∑ j ∈ R,c j*x j) = ∑ b ∈ range a,x (mark M c b) := by
    dsimp [R]
    rw [sum_image (mark_injOn_range ha.le)]
    apply sum_congr rfl
    intro b hb
    have hh := mem_range.mp hb
    rw [mark_coeff_one (show b<rows M c-1 by omega),one_mul]
  rw [← heq]
  symm
  apply sum_subset hsub
  intro j hj hnot
  have hh := mem_range.mp hj
  have hma := mark_range ha
  have hb : j<M-1 := by omega
  rcases hbin j hb with h | h
  · simp [h]
  have hm : j ∈ marked M c := mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr h⟩
  obtain ⟨b,hb,hej⟩ := mark_surj hm
  have hl : b<a := by
    by_cases he : b<a
    · exact he
    exfalso
    rw [← hej] at hh
    by_cases he' : b=a
    · subst b; exact (lt_irrefl _ hh)
    · exact absurd ((mark_lt (show a<b by omega) hb).trans hh) (lt_irrefl _)
  exact (hnot (mem_image.mpr ⟨b,mem_range.mpr hl,hej⟩)).elim

theorem all_marked_budget {M : ℕ} {x c : ℕ → ℝ}
    (hM : 0<M) (hbin : ∀ j<M-1, c j=0 ∨ c j=1) :
    budget x c (M-1) = ∑ a ∈ range (rows M c),x (mark M c a) := by
  have hp := rows_pos (c := c) hM
  have he := weighted_mark_prefix (x := x) hbin (show rows M c-1<rows M c by omega)
  rw [mark_last hM] at he
  unfold budget
  conv_rhs => rw [show rows M c = (rows M c-1)+1 by omega,sum_range_succ]
  rw [mark_last hM,he,add_comm]

theorem exceptional_next_budget {M : ℕ} {x c : ℕ → ℝ}
    (hM : 0<M) (hbin : ∀ j<M-1, c j=0 ∨ c j=1) :
    budget x c M = x M + (∑ a ∈ range (rows M c),x (mark M c a)) -
      (1-c (M-1))*x (mark M c (rows M c-1)) := by
  rw [← all_marked_budget hM hbin,mark_last hM]
  unfold budget
  conv_lhs => arg 2; rw [show M=(M-1)+1 by omega,sum_range_succ]
  ring

theorem gap_log_bound {M n : ℕ} {x c : ℕ → ℝ}
    (hM : 0<M) (hMn : M≤n) (hf : Feasible n x c) (hc₀ : c 0=1)
    {a : ℕ} (ha : a<rows M c) :
    (∑ j ∈ range (mark M c a+1),log (x j)) ≤
      (∑ b ∈ range (a+1),log (x (mark M c b))) +
      ∑ b ∈ range (a+1), (gap M c b:ℝ)*(-log ((b:ℝ)+1)) := by
  induction a with
  | zero =>
    simp [mark_first_zero hM hc₀,gap,sum_range_succ]
  | succ a ih =>
    let d := gap M c (a+1)
    let p := mark M c a
    let q := mark M c (a+1)
    have hh := ih (show a<rows M c by omega)
    have hlt : p<q := mark_lt (show a<a+1 by omega) ha
    have hq : q=(p+1)+d := by
      have he : d = q-p-1 := by simp [d,p,q,gap]
      omega
    have hpart (j : ℕ) (hj : j ∈ range d) : log (x (p+1+j)) ≤ -log ((a:ℝ)+2) := by
      have hb := mem_range.mp hj
      have hidx : p+1+j<q := by omega
      have hd := gap_nonempty_filtration hM hMn hf (show 0<a+1 by omega) ha
        (show mark M c (a+1-1)<p+1+j by simpa [p] using (show p<p+1+j by omega))
        (show p+1+j<mark M c (a+1) from hidx)
      have hp : 0<x (p+1+j) := hf.1 _
        (hidx.trans ((mark_range ha).trans_le hMn))
      have hy := log_le_log hp hd
      have he : ((a+1:ℕ):ℝ)+1=(a:ℝ)+2 := by push_cast; ring
      rw [he,log_div one_ne_zero (by positivity),log_one,zero_sub] at hy
      exact hy
    have hgap : (∑ j ∈ range d,log (x (p+1+j))) ≤ (d:ℝ)*(-log ((a:ℝ)+2)) := by
      calc
        _ ≤ ∑ _ ∈ range d,(-log ((a:ℝ)+2)) := sum_le_sum hpart
        _ = _ := by simp [nsmul_eq_mul]
    change (∑ j ∈ range (q+1),log (x j)) ≤
      (∑ b ∈ range (a+1+1),log (x (mark M c b))) +
      ∑ b ∈ range (a+1+1), (gap M c b:ℝ)*(-log ((b:ℝ)+1))
    rw [sum_range_succ, hq, sum_range_add]
    conv_rhs => arg 1; rw [sum_range_succ]
    conv_rhs => arg 2; rw [sum_range_succ]
    have he : ((a+1:ℕ):ℝ)+1 = (a:ℝ)+2 := by push_cast; ring
    rw [he]
    change (∑ i ∈ range (p+1), log (x i)) + (∑ i ∈ range d, log (x (p+1+i))) +
        log (x ((p+1)+d)) ≤
      _ + log (x q) + (_ + (d:ℝ)*(-log ((a:ℝ)+2)))
    rw [← hq]
    exact (by linarith)

theorem gap_log_bound_all {M n : ℕ} {x c : ℕ → ℝ}
    (hM : 0<M) (hMn : M≤n) (hf : Feasible n x c) (hc₀ : c 0=1) :
    (∑ j ∈ range M,log (x j)) ≤
      (∑ b ∈ range (rows M c),log (x (mark M c b))) +
      ∑ b ∈ range (rows M c), (gap M c b:ℝ)*(-log ((b:ℝ)+1)) := by
  have hp := rows_pos (c := c) hM
  have hh := gap_log_bound hM hMn hf hc₀ (show rows M c-1<rows M c by omega)
  rw [mark_last hM,show M-1+1=M by omega,
    show rows M c-1+1=rows M c by omega] at hh
  exact hh

end
end FranklV10MarkedBudget
#print axioms FranklV10MarkedBudget.all_marked_budget
#print axioms FranklV10MarkedBudget.exceptional_next_budget
#print axioms FranklV10MarkedBudget.gap_log_bound_all
