import Suite.FranklV10WeightedPivot
import Suite.FranklV10WeightedRow
import Suite.FranklV10GridAverage
import Suite.FranklV10FullGrid

namespace FranklV10WeightedActual
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklV10ActualPivot FranklV10GridAverage FranklV10WeightedField FranklV10WeightedRow
  FranklV10WeightedPivot FranklPivotAssembly FranklPivotPrice
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem partition_pos_of_nonempty {X P : Type*} [DecidableEq X] [DecidableEq P]
    (S : Finset X) (p : X→P) (f : X→ℝ) (hn : S.Nonempty) : 0<partition S p f := by
  obtain ⟨x,hx⟩ := hn
  have hprof : p x∈S.image p := mem_image_of_mem _ hx
  have hN : (S.filter (fun y => p y=p x)).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hp : 0<profileWeight S p f (p x) := by
    rw [profileWeight,dif_pos hN]
    exact exp_pos _
  unfold partition
  exact hp.trans_le (single_le_sum (fun y _ => profileWeight_nonneg _ _ _ y) hprof)

theorem restore_antitone {i : V} {k : ℕ} {f : (V→ℕ)→ℝ} (hf : Antitone f) :
    Antitone (fun x => f (Function.update x i k)) := by
  intro a b hab
  apply hf
  intro j
  by_cases hj : j=i
  · subst j; simp
  · simpa [Function.update_of_ne hj] using hab j

theorem actual_distinguished_separated (Q : Finset (V→ℕ)) (m : V→ℕ) (i : V)
    {a b : ℕ} (hab : a<b) :
    Disjoint (((distinguished (grid m) i (pivotWitness Q m i) (pivotSet Q m i) a).image (answers Q)))
      (((row (grid m) i b).image (answers Q))) := by
  by_cases hs : a∈pivotSet Q m i
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨u,hu,hup⟩ := mem_image.mp hp
    obtain ⟨v,hv,hvp⟩ := mem_image.mp hp'
    simp only [distinguished,if_pos hs] at hu
    have hQ := chooseWitness_spec (m := m) (mem_filter.mp hs).2
    have he := mem_filter.mpr ⟨hQ.1,(mem_filter.mp hu).2⟩
    change pivotWitness Q m i a∈answers Q u at he
    rw [hup,← hvp] at he
    have hh := (mem_filter.mp he).2 i
    have heq : pivotWitness Q m i a i=a+1 := hQ.2.1
    have hrow : v i=b+1 := (mem_filter.mp hv).2
    have hh' : b+1≤a+1 := calc
      _ = v i := hrow.symm
      _ ≤ pivotWitness Q m i a i := hh
      _ = _ := heq
    omega
  · simp [distinguished,hs]

/-- Actual weighted coordinate-induction step for §5. Refining max-exponential
profile weights through row projection and shortening accounts for the field
with the same pivot-price choices already proved for Theorem 1. -/
theorem weighted_actual_pivot_from_induction
    (Q : Finset (V→ℕ)) (m : V→ℕ) (i : V) (f : (V→ℕ)→ℝ) (hf : Antitone f)
    (hm : ∀ j,1≤m j) (hi : 1<m i) (hQ : ∀ e∈Q,admissible m e)
    (ih : ∀ b : V→ℕ, ∀ S : Finset (V→ℕ), ∀ g : (V→ℕ)→ℝ,
      (univ.filter (fun j => 1<b j)).card < (univ.filter (fun j => 1<m j)).card →
      (∀ j,1≤b j) → (∀ e∈S,admissible b e) → Antitone g →
      harmonicScore S b+mean b g ≤ log (partition (grid b) (answers S) g))
    (hpay : (pivotW Q m i ≤ ∑ h ∈ range (m i-1),charge (m i) ((h:ℝ)+1) (pivotC Q m i h)) ∨
      (m i=3 ∧ 1/2≤pivotC Q m i 1 ∧ pivotW Q m i ≤
        harmonic 1*pivotC Q m i 0+harmonic 2*pivotC Q m i 1)) :
    harmonicScore Q m+mean m f ≤ log (partition (grid m) (answers Q) f) := by
  have hkeep (b : V→ℕ) (h : ℕ) (hb : ∀ j,1≤b j) (hbm : b≤m) (hr : h+1≤b i) :
      exp (R Q m i h+meanRow m i f h-loss Q m b i h) ≤
        partition (row (grid b) i h) (answers Q) f := by
    let g := fun x => f (Function.update x i (h+1))
    have hg : Antitone g := restore_antitone hf
    have hsmall := ih (rowDims b i) (rowQueries Q h i b) g
      (proper_heads_decrease hi hbm) (rowDim_pos b i hb) (row_queries_admissible hQ hb) hg
    have hs := kept_le_row_score (i := i) (h := h) hb hbm hQ
    rw [kept_eq_R_sub_loss] at hs
    have havg := mean_shorten_grid (rowDims m i) (rowDims b i) g
      (rowDim_pos b i hb) (rowDim_le i hbm) hg
    change meanRow m i f h ≤ mean (rowDims b i) g at havg
    have hZ := partition_pos_of_nonempty (grid (rowDims b i))
      (answers (rowQueries Q h i b)) g (card_pos.mp (grid_pos _ (rowDim_pos b i hb)))
    rw [weighted_row_restriction Q b i h hr f]
    change _ ≤ partition (grid (rowDims b i)) (answers (rowQueries Q h i b)) g
    rw [← exp_log hZ]
    exact exp_monotone (by linarith only [hs,hsmall,havg])
  have hrow (h : ℕ) (hh : h<m i) :
      exp (R Q m i h+meanRow m i f h) ≤ partition (row (grid m) i h) (answers Q) f := by
    simpa [loss_full_box_zero] using hkeep m h hm le_rfl (by omega)
  have hd (h : ℕ) (hh : h<m i-1) :
      pivotC Q m i h*exp (R Q m i h+meanRow m i f h) ≤
        partition (distinguished (grid m) i (pivotWitness Q m i) (pivotSet Q m i) h) (answers Q) f := by
    by_cases hs : h∈pivotSet Q m i
    · have hqw := chooseWitness_spec (m := m) (mem_filter.mp hs).2
      have hB := hQ _ hqw.1
      let b := pivotWitness Q m i h
      have hbm : b≤m := fun j => (hB j).2
      rw [pivotC,if_pos hs,← exp_add,add_comm,← sub_eq_add_neg,distinguished_eq_row hs rfl hbm]
      exact hkeep b h (fun j => (hB j).1) hbm (by rw [show b i=h+1 from hqw.2.1])
    · have hz : distinguished (grid m) i (pivotWitness Q m i) (pivotSet Q m i) h=∅ := by
        simp [distinguished,hs]
      rw [hz]
      simp [pivotC,hs,partition]
  have hsubset (h : ℕ) :
      distinguished (grid m) i (pivotWitness Q m i) (pivotSet Q m i) h ⊆ row (grid m) i h := by
    unfold distinguished; split_ifs <;> simp
  have hh := weighted_pivot_harmonic (grid m) (row (grid m) i)
    (distinguished (grid m) i (pivotWitness Q m i) (pivotSet Q m i)) (answers Q) f
    (nonpivot Q m i) (fun a => chooseWitness Q m a i) (condWeight Q m i) (meanRow m i f)
    (row_mean_antitone _ _ _ hf) (m i) (by omega)
    (fun _ _ => filter_subset _ _) (fun h _ => hsubset h)
    (fun a _ b _ ab => actual_distinguished_separated Q m i ab)
    (by intro a ha; exact (hQ _ (chooseWitness_spec (m := m) (mem_filter.mp ha).2.2).1 i).2)
    (fun a ha => condWeight_nonneg ha) (pivotC Q m i) (fun h _ => pivotC_bounds _ _ _ _)
    (pivotW Q m i) hrow hd hpay
  rw [← mean_eq_row_mean m i f hm] at hh
  rw [score_split,add_right_comm]
  exact hh

end
end FranklV10WeightedActual
#print axioms FranklV10WeightedActual.weighted_actual_pivot_from_induction
