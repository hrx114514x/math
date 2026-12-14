import Suite.FranklV10HeadAccounting
import Suite.FranklV10PivotClosure

namespace FranklV10ActualPivot
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklPivotAccounting FranklPivotAssembly FranklPivotPrice
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def loss (Q : Finset (V → ℕ)) (m b : V → ℕ) (i : V) (h : ℕ) :=
  ∑ a ∈ (nonpivot Q m i).filter (fun a => h<chooseWitness Q m a i ∧ b a.1≤a.2), condWeight Q m i a

def R (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) :=
  rowScore (nonpivot Q m i) (fun a => chooseWitness Q m a i) (condWeight Q m i)

def pivotWitness (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) (h : ℕ) :=
  chooseWitness Q m ⟨i,h+1⟩

def pivotSet (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) :=
  (range (m i - 1)).filter (fun h => available Q ⟨i,h+1⟩)

def pivotC (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) (h : ℕ) :=
  if h∈pivotSet Q m i then exp (-loss Q m (pivotWitness Q m i h) i h) else 0

def pivotW (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) :=
  ∑ h ∈ range (m i-1), harmonic ((h:ℝ)+1)*maximalVisibility Q m i (h+1)

theorem loss_nonneg (Q : Finset (V → ℕ)) (m b : V → ℕ) (i : V) (h : ℕ) :
    0≤loss Q m b i h := by
  unfold loss
  exact sum_nonneg (fun a ha => condWeight_nonneg (mem_filter.mp ha).1)

theorem pivotC_bounds (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) (h : ℕ) :
    0≤pivotC Q m i h ∧ pivotC Q m i h≤1 := by
  unfold pivotC
  split_ifs
  · refine ⟨(exp_pos _).le,?_⟩
    rw [← exp_zero,exp_le_exp]
    exact neg_nonpos.mpr (loss_nonneg _ _ _ _ _)
  · exact ⟨le_rfl,zero_le_one⟩

theorem kept_eq_R_sub_loss (Q : Finset (V → ℕ)) (m b : V → ℕ) (i : V) (h : ℕ) :
    (∑ a ∈ kept Q m b i h, condWeight Q m i a) = R Q m i h-loss Q m b i h := by
  unfold kept R rowScore loss
  rw [sum_filter,sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h₁ : h<chooseWitness Q m a i
  · by_cases h₂ : a.2<b a.1
    · simp [h₁,h₂,not_le.mpr h₂]
    · simp [h₁,h₂,le_of_not_gt h₂]
  · simp [h₁]

theorem loss_full_box_zero (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) (h : ℕ) :
    loss Q m m i h=0 := by
  unfold loss
  apply sum_eq_zero
  intro a ha
  have hh := mem_filter.mp ha
  have hp := (mem_heads.mp (mem_filter.mp hh.1).1).2
  exact ((not_le_of_gt hp) hh.2.2).elim

theorem score_split (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) :
    harmonicScore Q m = (∑ a ∈ nonpivot Q m i,
      (chooseWitness Q m a i:ℝ)/(m i)*condWeight Q m i a) + pivotW Q m i := by
  let f : Head V → ℝ := fun a => harmonic a.2*maximalVisibility Q m a.1 a.2
  have hP : (∑ h ∈ range (m i-1), harmonic ((h:ℝ)+1)*maximalVisibility Q m i (h+1)) =
      ∑ k ∈ Ico 1 (m i), harmonic k*maximalVisibility Q m i k := by
    by_cases hm : 0<m i
    · apply sum_bij (fun a _ => a+1)
      · intro a ha
        have h := mem_range.mp ha
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      · intro a ha b hb h; omega
      · intro b hb
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hb
        exact ⟨b-1,mem_range.mpr (by omega),by omega⟩
      · intro a ha; push_cast; rfl
    · have he : m i=0 := by omega
      simp [he]
  have hH (a : Head V) (ha : a∈heads m) :
      f a =
        ((if a.1≠i ∧ available Q a then
          (chooseWitness Q m a i:ℝ)/(m i)*condWeight Q m i a else 0) +
        (if a.1=i then f a else 0)) := by
    by_cases h : a.1=i
    · simp [h]
    by_cases he : available Q a
    · have hx : a.1≠i ∧ available Q a := ⟨h,he⟩
      rw [if_pos hx,if_neg h,add_zero]
      unfold f condWeight
      rw [(chooseWitness_spec (m := m) he).2.2,visibility_project_factor h]
      ring
    · have hz : maximalVisibility Q m a.1 a.2=0 := by
        unfold maximalVisibility
        have he' : ¬ (Q.filter (fun e => e a.1=a.2)).Nonempty := he
        rw [dif_neg he']
      simp [f,h,he,hz]
  rw [score_as_heads,show (∑ a ∈ heads m,harmonic a.2*maximalVisibility Q m a.1 a.2) =
    ∑ a ∈ heads m,f a from rfl]
  rw [sum_congr rfl hH,sum_add_distrib]
  have hA : (∑ a ∈ heads m,if a.1≠i ∧ available Q a then
          (chooseWitness Q m a i:ℝ)/(m i)*condWeight Q m i a else 0) =
      ∑ a ∈ nonpivot Q m i,(chooseWitness Q m a i:ℝ)/(m i)*condWeight Q m i a := by
    rw [nonpivot,sum_filter]
  rw [hA]
  congr 1
  unfold pivotW
  rw [hP,heads,sum_sigma,sum_eq_single i]
  · simp [f]
  · intro j _ hj
    simp [hj]
  · simp

/-- Actual coordinate induction supplies all row/profile bounds, and the
remaining global task is only to choose a pivot and pay its actual price. -/
theorem ordinary_pivot_from_induction
    (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V)
    (hm : ∀ j,1≤m j) (hi : 1<m i) (hQ : ∀ e∈Q, admissible m e)
    (ih : ∀ b : V → ℕ, ∀ S : Finset (V → ℕ),
      (univ.filter (fun j => 1<b j)).card < (univ.filter (fun j => 1<m j)).card →
      (∀ j,1≤b j) → (∀ e∈S,admissible b e) →
      harmonicScore S b ≤ log ((grid b).image (answers S)).card)
    (hpay : (pivotW Q m i ≤ ∑ h ∈ range (m i-1), charge (m i) ((h:ℝ)+1) (pivotC Q m i h)) ∨
      (m i=3 ∧ 1/2≤pivotC Q m i 1 ∧ pivotW Q m i ≤
        harmonic 1*pivotC Q m i 0 + harmonic 2*pivotC Q m i 1)) :
    harmonicScore Q m ≤ log ((grid m).image (answers Q)).card := by
  have hw (h : ℕ) (hs : h∈pivotSet Q m i) :
      pivotWitness Q m i h ∈ Q ∧ pivotWitness Q m i h i=h+1 := by
    have hh := chooseWitness_spec (m := m) (mem_filter.mp hs).2
    exact ⟨hh.1,hh.2.1⟩
  have hh (b : V → ℕ) (h : ℕ) (hb : ∀ j,1≤b j) (hbm : b≤m) (hr : h+1≤b i) :
      exp (R Q m i h-loss Q m b i h) ≤ (((row (grid b) i h).image (answers Q)).card : ℝ) := by
    have hin := ih (rowDims b i) (rowQueries Q h i b)
      (proper_heads_decrease hi hbm) (rowDim_pos b i hb) (row_queries_admissible hQ hb)
    have hscore := kept_le_row_score (i := i) (h := h) hb hbm hQ
    rw [kept_eq_R_sub_loss] at hscore
    have hN : 0 < (((grid (rowDims b i)).image (answers (rowQueries Q h i b))).card : ℝ) := by
      apply Nat.cast_pos.mpr
      apply card_pos.mpr
      have hz : (fun _ : V => (1:ℕ)) ∈ grid (rowDims b i) :=
        mem_grid.mpr (fun j => ⟨le_rfl,rowDim_pos b i hb j⟩)
      exact ⟨_,mem_image_of_mem _ hz⟩
    rw [row_profile_eq _ _ _ _ hr]
    rw [← exp_log hN]
    exact exp_monotone (hscore.trans hin)
  have hrow (k : ℕ) (hk : k<m i) :
      exp (R Q m i k) ≤ (((row (grid m) i k).image (answers Q)).card : ℝ) := by
    simpa [loss_full_box_zero] using hh m k hm le_rfl (by omega)
  have hdist (h : ℕ) (hk : h<m i-1) :
      pivotC Q m i h * exp (R Q m i h) ≤
        (((distinguished (grid m) i (pivotWitness Q m i) (pivotSet Q m i) h).image (answers Q)).card : ℝ) := by
    unfold pivotC
    by_cases hs : h∈pivotSet Q m i
    · rw [if_pos hs,← exp_add,add_comm,← sub_eq_add_neg]
      have hb := hQ _ (hw h hs).1
      have hbm : pivotWitness Q m i h ≤ m := fun j => (hb j).2
      rw [distinguished_eq_row hs rfl hbm]
      exact hh _ _ (fun j => (hb j).1) hbm (by rw [(hw h hs).2])
    · simp [hs]
  rw [score_split]
  apply FranklV10PivotClosure.pivot_harmonic_from_row_bounds _ _ _ Q (grid m) i (m i)
    (by omega) _ _ hw _ (fun a ha => condWeight_nonneg ha)
    (pivotC Q m i) (fun h _ => pivotC_bounds _ _ _ _) _ hrow hdist hpay
  intro a ha
  have hw' := chooseWitness_spec (m := m) (mem_filter.mp ha).2.2
  exact (hQ _ hw'.1 i).2

end
end FranklV10ActualPivot
#print axioms FranklV10ActualPivot.ordinary_pivot_from_induction
