import Suite.FranklV10MarkedPrice
import Suite.FranklV10SmallBase
import Suite.FranklV10TerminalProduct

namespace FranklV10ScalarComplete
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax FranklV10Minimal
  FranklV10MarkedIndex FranklV10MarkedBudget FranklV10MarkedPrice FranklV10Reduction
open scoped Classical
noncomputable section

theorem log_marked_binary (r : ℕ) (y : ℕ → ℝ) (hr : 0<r)
    (hy : ∀ a<r, 0<y a) (hs : ∑ a ∈ range r,y a = 1) :
    ∑ a ∈ range r,log (y a) ≤ -(r:ℝ)*log r := by
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hP := FranklV10TerminalProduct.arith_geom_rows r y hr hy
  rw [hs] at hP
  have hp := prod_pos (fun a ha => hy a (mem_range.mp ha))
  have hh := log_le_log hp hP
  rw [log_prod _ _ (fun a ha => (hy a (mem_range.mp ha)).ne'),log_pow,
    log_div one_ne_zero hr'.ne',log_one,zero_sub] at hh
  linarith

theorem log_marked_exceptional (r : ℕ) (m z : ℝ) (y : ℕ → ℝ)
    (hr : 0<r) (hm : (r:ℝ)+1 ≤ m) (hz : 0<z)
    (hy : ∀ a<r, 0<y a) (hanti : Antitone y)
    (hs : ∑ a ∈ range r,y a ≤ 1)
    (hT : z ≤ 1-(∑ a ∈ range r,y a)+(1-1/m)*y (r-1)) :
    log z+(∑ a ∈ range r,log (y a)) ≤ log (1-1/m)-((r:ℝ)+1)*log r := by
  have hb := FranklV10TerminalProduct.terminal_product_bound r m z y hr hm hz.le hy hanti hs hT
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hp := prod_pos (fun a ha => hy a (mem_range.mp ha))
  have hm' : 1<m := by linarith
  have hv : 0<1-1/m := sub_pos.mpr ((div_lt_one (by linarith : 0<m)).mpr hm')
  have hh := log_le_log (mul_pos hz hp) hb
  rw [log_mul hz.ne' hp.ne',log_prod _ _ (fun a ha => (hy a (mem_range.mp ha)).ne'),
    log_div hv.ne' (pow_ne_zero _ hr'.ne'),log_pow] at hh
  push_cast at hh
  exact hh

theorem mark_antitone {M : ℕ} {x c : ℕ → ℝ} (hM : 0<M) (ho : Antitone x) :
    Antitone (fun a => x (mark M c a)) := by
  intro a b hab
  apply ho
  by_cases hb : b<rows M c
  · by_cases h : a=b
    · simp [h]
    · exact (mark_lt (lt_of_le_of_ne hab h) hb).le
  · have hb' : mark M c b=M-1 := by simp [mark,hb]
    rw [hb']
    by_cases ha : a<rows M c
    · have h := mark_range ha
      omega
    · simp [mark,ha]

theorem terminal_charge_eq {m : ℝ} (hm : 1<m) :
    charge m (m-1) (1/m) = -(log (1-1/m))/m := by
  have hmp : 0<m := by linarith
  have hf : 1-1/m = (m-1)/m := by field_simp
  have hlog : -(log (1-1/m)) = harmonic (m-1) := by
    rw [hf,harmonic,show m-1+1=m by ring,log_div (by linarith : m-1 ≠ 0) hmp.ne',
      log_div hmp.ne' (by linarith : m-1 ≠ 0)]
    ring
  rw [charge_terminal_linear hm le_rfl (div_le_one hmp |>.mpr hm.le),hlog]
  ring

theorem reduced_binary (n : ℕ) (hn : 4≤n) (x c : ℕ → ℝ) (hf : Feasible n x c)
    (hT : budget x c (n-1)=1) (hc₀ : c 0=1)
    (hbin : ∀ j<n-1, c j=0 ∨ c j=1) : objective n x c ≤ 0 := by
  let r := rows n c
  let y := fun a => x (mark n c a)
  have hr : 0<r := rows_pos (by omega : 0<n)
  have hy (a : ℕ) (ha : a<r) : 0<y a := hf.1 _ (mark_range ha)
  have hs : ∑ a ∈ range r,y a = 1 := by
    change (∑ a ∈ range (rows n c),x (mark n c a)) = 1
    rwa [← all_marked_budget (by omega : 0<n) hbin]
  have hlog := log_marked_binary r y hr hy hs
  have hgap := gap_log_bound_all (by omega : 0<n) (Nat.le_refl n) hf hc₀
  have hp := marked_price (n := n) (by omega : 0<n) hbin
  have hnum := numeric_gap_bound hr (gap n c) 0 (Or.inl rfl)
    (show r + (∑ a ∈ range r,gap n c a) + 0 = n by
      simpa using total_gap (c := c) (by omega : 0<n))
  have hlog' : (∑ j ∈ range n,log (x j))/(n:ℝ) ≤
      (-(r:ℝ)*log r + ∑ a ∈ range r,(gap n c a:ℝ)*(-log ((a:ℝ)+1)))/(n:ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact hgap.trans (add_le_add_right hlog _)
  simp only [Nat.cast_zero,add_zero] at hnum
  unfold objective
  rw [hp]
  rw [add_div] at hlog'
  have he : (-(r:ℝ)*log r)/(n:ℝ) = -((r:ℝ)/n)*log r := by ring
  rw [he] at hlog'
  linarith

theorem reduced_exceptional (n : ℕ) (hn : 4≤n) (x c : ℕ → ℝ) (hf : Feasible n x c)
    (hT : budget x c (n-1)=1) (hc₀ : c 0=1) (hC : c (n-2)=1/(n:ℝ))
    (hbin : ∀ j<n-2, c j=0 ∨ c j=1) : objective n x c ≤ 0 := by
  let M := n-1
  let r := rows M c
  let y := fun a => x (mark M c a)
  let z := x M
  have hM : 0<M := by dsimp [M]; omega
  have hMn : M≤n := by dsimp [M]; omega
  have hM1 : M-1=n-2 := by dsimp [M]; omega
  have hMn' : (M:ℝ)=(n:ℝ)-1 := by
    have he : M+1=n := by dsimp [M]; omega
    have he' : (M:ℝ)+1=(n:ℝ) := by exact_mod_cast he
    linarith
  have hbin' : ∀ j<M-1, c j=0 ∨ c j=1 := by simpa [hM1]
  have hr : 0<r := rows_pos hM
  have hrM : r≤M := (card_filter_le _ _).trans (by simp)
  have hrn : (r:ℝ)+1 ≤ (n:ℝ) := by
    exact_mod_cast (show r+1≤n by dsimp [M] at hrM; omega)
  have hz : 0<z := hf.1 _ (by dsimp [M]; omega)
  have hy (a : ℕ) (ha : a<r) : 0<y a := hf.1 _ ((mark_range ha).trans_le hMn)
  have hs : ∑ a ∈ range r,y a ≤ 1 := by
    change (∑ a ∈ range (rows M c),x (mark M c a)) ≤ 1
    rw [← all_marked_budget hM hbin']
    exact hf.2.2.2 _ (by omega)
  have ht : z ≤ 1-(∑ a ∈ range r,y a)+(1-1/(n:ℝ))*y (r-1) := by
    change budget x c M = 1 at hT
    rw [exceptional_next_budget hM hbin',hM1,hC] at hT
    exact (by dsimp [r,y,z]; linarith)
  have hlog := log_marked_exceptional r n z y hr hrn hz hy (mark_antitone hM hf.2.1) hs ht
  have hgap := gap_log_bound_all hM hMn hf hc₀
  have hp := marked_price (n := n) hM hbin'
  have hnum := numeric_gap_bound hr (gap M c) 1 (Or.inr rfl)
    (show r + (∑ a ∈ range r,gap M c a) + 1 = n by
      rw [total_gap hM]; dsimp [M]; omega)
  have hlog' : (∑ j ∈ range n,log (x j))/(n:ℝ) ≤
      (log (1-1/(n:ℝ))-((r:ℝ)+1)*log r +
        ∑ a ∈ range r,(gap M c a:ℝ)*(-log ((a:ℝ)+1)))/(n:ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    conv_lhs => rw [show n=M+1 by dsimp [M]; omega,sum_range_succ]
    change (∑ j ∈ range M,log (x j))+log z ≤ _
    linarith only [hgap,hlog]
  have hlast : charge n ((M-1:ℕ)+1) (c (M-1)) = -(log (1-1/(n:ℝ)))/(n:ℝ) := by
    have he : (((M-1:ℕ):ℝ)+1)=(M:ℝ) := by
      exact_mod_cast (show M-1+1=M by omega)
    rw [he,hMn',hM1,hC]
    exact terminal_charge_eq (by exact_mod_cast (show 1<n by omega))
  have hP : (∑ j ∈ range (n-1),charge n ((j:ℝ)+1) (c j)) =
      (∑ a ∈ Ico 1 r,harmonic ((a:ℝ)+∑ b ∈ range a,(gap M c b:ℝ))) -
      (log (1-1/(n:ℝ)))/(n:ℝ) := by
    change (∑ j ∈ range M,charge n ((j:ℝ)+1) (c j)) = _
    conv_lhs => rw [show M=(M-1)+1 by omega,sum_range_succ]
    rw [hp,hlast]
    ring
  simp only [Nat.cast_one] at hnum
  unfold objective
  rw [hP]
  rw [add_div,sub_div] at hlog'
  have he : (((r:ℝ)+1)*log r)/(n:ℝ) = (((r:ℝ)+1)/n)*log r := by ring
  rw [he] at hlog'
  linarith

theorem reduced_closed (n : ℕ) (hn : 4≤n) (x c : ℕ → ℝ) (hf : Feasible n x c)
    (hr : Reduced n x c) : objective n x c ≤ 0 := by
  obtain ⟨hT,_,hc,hfirst,_⟩ := hr
  have hc₀ : c 0=1 := by
    rcases hc 0 (by omega) with he | he | ⟨he,_⟩
    · exact (hfirst.ne' he).elim
    · exact he
    · omega
  by_cases he : c (n-2)=1/(n:ℝ)
  · apply reduced_exceptional n hn x c hf hT hc₀ he
    intro j hj
    rcases hc j (by omega) with h | h | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · apply reduced_binary n hn x c hf hT hc₀
    intro j hj
    rcases hc j hj with h | h | ⟨h,hh⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (he (h ▸ hh)).elim

/-- Lemma 2, ordinary normalized inequality in all finite row dimensions,
with actual prefix budgets, arbitrary coefficients in [0,1], and no
remaining conditional lemmas. -/
theorem normalized_scalar_all (n : ℕ) (x c : ℕ → ℝ) (hf : Feasible n x c) :
    objective n x c ≤ 0 :=
  scalar_of_reduced FranklV10SmallBase.up_to_three reduced_closed n x c hf

/-- Original unnormalized scalar inequality for any positive common upper
bound on the prefix budgets (and hence for their finite maximum). -/
theorem scalar_all (n : ℕ) (x c : ℕ → ℝ) (A : ℝ) (hn : 0<n)
    (hA : 0<A) (hx : ∀ j<n, 0<x j) (ho : Antitone x)
    (hc : ∀ j<n-1, 0≤c j ∧ c j≤1) (hb : ∀ j<n, budget x c j ≤ A) :
    objective n x c ≤ log A := by
  let y := fun j => x j/A
  have hf : Feasible n y c := by
    refine ⟨(fun j hj => div_pos (hx j hj) hA),
      (fun i j hij => div_le_div_of_nonneg_right (ho hij) hA.le),hc,?_⟩
    intro j hj
    have he : budget y c j = budget x c j/A := by
      unfold budget
      dsimp [y]
      rw [add_div,sum_div]
      simp [mul_div_assoc]
    rw [he]
    exact (div_le_one hA).mpr (hb _ hj)
  have ht := normalized_scalar_all n y c hf
  change objective n (fun j => x j/A) c ≤ 0 at ht
  rw [FranklV10Branches.objective_scale_down n x c A hn hx hA] at ht
  linarith

end
end FranklV10ScalarComplete
#print axioms FranklV10ScalarComplete.reduced_closed
#print axioms FranklV10ScalarComplete.normalized_scalar_all
#print axioms FranklV10ScalarComplete.scalar_all
