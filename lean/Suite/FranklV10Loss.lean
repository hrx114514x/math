import Suite.FranklV10ActualPivot
import Suite.FranklPivotCompensate
import Suite.FranklGapTelescoping

namespace FranklV10Loss
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklPivotPrice FranklV10ActualPivot
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def lostHeads (m b : V → ℕ) (i : V) : Finset (Head V) :=
  (univ.erase i).sigma (fun j => Ico (b j) (m j))

def conditionalVisibility (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) (h : ℕ) (a : Head V) : ℝ :=
  if available Q a ∧ h<chooseWitness Q m a i then
    visibility (rowDims m i) a.1 (project i (chooseWitness Q m a)) else 0

def L (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) (h : ℕ) (a : Head V) :=
  harmonic a.2*conditionalVisibility Q m i h a

def U (a : Head V) := harmonic a.2

theorem mem_lost {m b : V → ℕ} {i : V} {a : Head V} :
    a∈lostHeads m b i ↔ a.1≠i ∧ b a.1≤a.2 ∧ a.2<m a.1 := by
  simp [lostHeads,mem_erase]

theorem loss_eq_lost_sum (Q : Finset (V → ℕ)) (m b : V → ℕ) (i : V) (h : ℕ)
    (hb : ∀ j,1≤b j) :
    loss Q m b i h = ∑ a ∈ lostHeads m b i,L Q m i h a := by
  let S := (nonpivot Q m i).filter (fun a => h<chooseWitness Q m a i ∧ b a.1≤a.2)
  let T := lostHeads m b i
  have hST : S ⊆ T := by
    intro a ha
    obtain ⟨hn,⟨_,hk⟩⟩ := mem_filter.mp ha
    obtain ⟨hu,⟨hi,_⟩⟩ := mem_filter.mp hn
    exact mem_lost.mpr ⟨hi,hk,(mem_heads.mp hu).2⟩
  change (∑ a ∈ S,condWeight Q m i a) = ∑ a ∈ T,L Q m i h a
  calc
    _ = ∑ a ∈ S,L Q m i h a := by
      apply sum_congr rfl; intro a ha
      have hh := mem_filter.mp ha
      have hu := mem_filter.mp hh.1
      simp [L,conditionalVisibility,condWeight,hu.2.2,hh.2.1]
    _ = _ := by
      apply sum_subset hST
      intro a ha hs
      obtain ⟨hi,hka,hk⟩ := mem_lost.mp ha
      have hn : ¬(available Q a ∧ h<chooseWitness Q m a i) := by
        rintro ⟨hw,ht⟩
        exact hs (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_heads.mpr ⟨(hb _).trans hka,hk⟩,hi,hw⟩,ht,hka⟩)
      simp [L,conditionalVisibility,hn]

theorem condVisibility_mem_Icc {Q : Finset (V → ℕ)} {m : V → ℕ}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j) (i : V) (h : ℕ) (a : Head V) :
    0≤conditionalVisibility Q m i h a ∧ conditionalVisibility Q m i h a≤1 := by
  unfold conditionalVisibility
  split_ifs with hh
  · have hw := chooseWitness_spec (m := m) hh.1
    have hb : project i (chooseWitness Q m a) ≤ rowDims m i := by
      intro j
      by_cases he : j=i
      · subst j; simp [project,rowDims]
      · simpa [project,rowDims,Function.update_of_ne he] using (hQ _ hw.1 j).2
    unfold visibility
    refine ⟨by positivity,?_⟩
    apply prod_le_one
    · intro j _; positivity
    · intro j _
      have hp : (0:ℝ)<rowDims m i j := by exact_mod_cast (rowDim_pos m i hm j)
      exact (div_le_one hp).mpr (by exact_mod_cast hb j)
  · exact ⟨le_rfl,zero_le_one⟩

theorem L_le_U {Q : Finset (V → ℕ)} {m b : V → ℕ} {i : V} {h : ℕ}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j) (hb : ∀ j,1≤b j)
    {a : Head V} (ha : a∈lostHeads m b i) : L Q m i h a ≤ U a := by
  have hk : (0:ℝ)<a.2 := by exact_mod_cast ((hb _).trans (mem_lost.mp ha).2.1)
  unfold L U
  simpa using mul_le_mul_of_nonneg_left (condVisibility_mem_Icc hQ hm i h a).2 (harmonic_pos hk).le

theorem sum_U {m b : V → ℕ} {i : V} (hb : ∀ j,1≤b j) (hbm : b≤m) :
    (∑ a ∈ lostHeads m b i,U a) = -log (visibility m i b) := by
  have hpos (j : V) : (0:ℝ)<(b j:ℝ)/(m j) := by
    have hp : (0:ℝ)<b j := by exact_mod_cast (hb j)
    have hmp : (0:ℝ)<m j := hp.trans_le (by exact_mod_cast hbm j)
    positivity
  unfold lostHeads U visibility
  rw [sum_sigma,log_prod _ _ (fun j _ => (hpos j).ne'),← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  have hp : (0:ℝ)<b j := by exact_mod_cast (hb j)
  have hmp : (0:ℝ)<m j := hp.trans_le (by exact_mod_cast hbm j)
  have hh := FranklGapTelescoping.harmonic_Ico_shift (b j) (m j) 0 (hb j) (hbm j) le_rfl
  simp only [add_zero] at hh
  rw [hh,log_div hp.ne' hmp.ne']
  ring

theorem visibility_pos {m b : V → ℕ} (hb : ∀ j,1≤b j) (hbm : b≤m) (i : V) :
    0<visibility m i b := by
  unfold visibility
  apply prod_pos
  intro j _
  have hp : (0:ℝ)<b j := by exact_mod_cast (hb j)
  have hm : (0:ℝ)<m j := hp.trans_le (by exact_mod_cast hbm j)
  exact div_pos hp hm

theorem visibility_le_exp_neg_loss {Q : Finset (V → ℕ)} {m b : V → ℕ} {i : V} {h : ℕ}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j) (hb : ∀ j,1≤b j) (hbm : b≤m) :
    visibility m i b ≤ exp (-loss Q m b i h) := by
  rw [← exp_log (visibility_pos hb hbm i),exp_le_exp,loss_eq_lost_sum Q m b i h hb]
  have he := sum_le_sum (fun a ha => L_le_U (i := i) (h := h) hQ hm hb (a := a) ha)
  rw [sum_U hb hbm] at he
  linarith

theorem terminal_conditional_discount {Q : Finset (V → ℕ)} {m : V → ℕ} {i j : V} {h : ℕ}
    (hj : j≠i) (hm : ∀ j,1≤m j) (hQ : ∀ e∈Q,admissible m e)
    (hfrac : (2/3:ℝ) ≤ ((h+1:ℕ):ℝ)/(m i))
    (hcap : maximalVisibility Q m j (m j-1) ≤ 1/2) :
    conditionalVisibility Q m i h ⟨j,m j-1⟩ ≤ 3/4 := by
  unfold conditionalVisibility
  split_ifs with hh
  · have hw := chooseWitness_spec (m := m) hh.1
    let e := chooseWitness Q m ⟨j,m j-1⟩
    have hV := hcap
    rw [hw.2.2,visibility_project_factor hj] at hV
    have hmp : (0:ℝ)<m i := by exact_mod_cast (hm i)
    have hfrac' : (2/3:ℝ) ≤ (e i:ℝ)/(m i) :=
      hfrac.trans (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hh.2)) hmp.le)
    exact remove_pivot_terminal_discount hfrac' (by unfold visibility; positivity) hV
  · norm_num

end
end FranklV10Loss
#print axioms FranklV10Loss.sum_U
#print axioms FranklV10Loss.visibility_le_exp_neg_loss
#print axioms FranklV10Loss.terminal_conditional_discount
