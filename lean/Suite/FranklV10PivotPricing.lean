import Suite.FranklV10Loss
import Suite.FranklV10BinaryGrid
import Suite.FranklPivotEasy

namespace FranklV10PivotPricing
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklPivotPrice FranklV10ActualPivot FranklV10Loss
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def q (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) (h : ℕ) :=
  maximalVisibility Q m i (h+1)

theorem q_not_available {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V} {h : ℕ}
    (ha : ¬ available Q ⟨i,h+1⟩) : q Q m i h=0 := by
  unfold q maximalVisibility
  exact dif_neg ha

theorem witness_bound_pair {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V} {h : ℕ}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j) (hh : h<m i-1) :
    0≤q Q m i h ∧ q Q m i h≤pivotC Q m i h := by
  by_cases ha : available Q ⟨i,h+1⟩
  · have hw := chooseWitness_spec (m := m) ha
    let b := pivotWitness Q m i h
    have hb := hQ _ hw.1
    have he : q Q m i h=visibility m i b := hw.2.2
    have hs : h∈pivotSet Q m i := mem_filter.mpr ⟨mem_range.mpr hh,ha⟩
    rw [he,pivotC,if_pos hs]
    have hbm : b≤m := fun j => (hb j).2
    exact ⟨(visibility_pos (fun j => (hb j).1) hbm i).le,
      visibility_le_exp_neg_loss hQ hm (fun j => (hb j).1) hbm⟩
  · rw [q_not_available ha]
    exact ⟨le_rfl,(pivotC_bounds Q m i h).1⟩

theorem harmonic_decreasing {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    harmonic b ≤ harmonic a := by
  have hb := ha.trans_le hab
  have he (t : ℝ) (ht : t≠0) : (t+1)/t = 1+1/t := by field_simp
  unfold harmonic
  rw [he a ha.ne',he b hb.ne']
  apply log_le_log (by positivity)
  exact add_le_add_left (div_le_div_of_nonneg_left zero_le_one ha hab) _

theorem two_shortened {m b : V → ℕ} {i : V}
    (hm : ∀ j,1≤m j) (hb : ∀ j,1≤b j) (hbm : b≤m)
    (hmax : ∀ j,m j≤m i) (hq : visibility m i b < 1/(m i:ℝ)) :
    ∃ j, ∃ l, j≠i ∧ l≠i ∧ j≠l ∧ b j<m j ∧ b l<m l := by
  have hmi : 0<(m i:ℝ) := by exact_mod_cast (hm i)
  have hF (j : V) (_ : j∈univ.erase i) : 1/(m i:ℝ) ≤ (b j:ℝ)/(m j) := by
    have hmj : 0<(m j:ℝ) := by exact_mod_cast (hm j)
    exact (div_le_div_of_nonneg_left zero_le_one hmj (by exact_mod_cast hmax j)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hb j) hmj.le)
  unfold visibility at hq
  obtain ⟨j,hj,l,hl,hjl,hfqj,hfql⟩ := FranklPivotProfiles.two_short_axes (univ.erase i)
    (fun k => (b k:ℝ)/(m k)) ((div_le_one hmi).mpr (by exact_mod_cast hm i)) hF hq
  have hL (j : V) (hh : (b j:ℝ)/(m j) ≠ 1) : b j<m j := by
    apply lt_of_le_of_ne (hbm j)
    intro he
    exact hh (by rw [he,div_self]; exact_mod_cast (show m j≠0 by have := hm j; omega))
  exact ⟨j,l,ne_of_mem_erase hj,ne_of_mem_erase hl,hjl,hL j hfqj,hL l hfql⟩

theorem first_conditional_discount {Q : Finset (V → ℕ)} {m : V → ℕ} {i j : V}
    (hj : j≠i) (hm : ∀ j,1≤m j) (hi : m i=3) (hmj : 1<m j)
    (hQ : ∀ e∈Q,admissible m e)
    (hcap : maximalVisibility Q m j (m j-1) ≤ 1/2) (hq : q Q m i 0≤1/10) :
    conditionalVisibility Q m i 0 ⟨j,m j-1⟩ ≤ 3/4 := by
  unfold conditionalVisibility
  split_ifs with hh
  · have hw := chooseWitness_spec (m := m) hh.1
    let e := chooseWitness Q m ⟨j,m j-1⟩
    have he := hQ _ hw.1
    by_cases hE : 2≤e i
    · have hfrac : (2/3:ℝ) ≤ (e i:ℝ)/(m i) := by
        rw [hi]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hE) (by norm_num)
      have hV := hcap
      rw [hw.2.2,visibility_project_factor hj] at hV
      exact remove_pivot_terminal_discount hfrac (by unfold visibility; positivity) hV
    · have hlo : 1≤e i := (he i).1
      have h0 : e i=1 := by omega
      have hP := witness_le_maximal (m := m) hw.1 (show e i=0+1 from h0)
      change visibility m i e ≤ q Q m i 0 at hP
      have hC : visibility m i e =
          ((e j:ℝ)/(m j))*visibility (rowDims m i) j (project i e) := by
        unfold visibility
        let S : Finset V := univ.erase i
        let T : Finset V := univ.erase j
        have hjS : j∈S := mem_erase.mpr ⟨hj,mem_univ _⟩
        have hiT : i∈T := mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩
        change (∏ k ∈ S,(e k:ℝ)/(m k)) =
          ((e j:ℝ)/(m j))*(∏ k ∈ T, (project i e k:ℝ)/(rowDims m i k))
        rw [← S.prod_erase_mul (fun k => (e k:ℝ)/(m k)) hjS,
          ← T.prod_erase_mul (fun k => (project i e k:ℝ)/(rowDims m i k)) hiT]
        have hhE : S.erase j=T.erase i := by ext k; simp [S,T,mem_erase,and_comm,and_left_comm]
        rw [← hhE]
        have ht : (∏ k ∈ S.erase j,(project i e k:ℝ)/(rowDims m i k)) =
          ∏ k ∈ S.erase j,(e k:ℝ)/(m k) := by
          apply prod_congr rfl
          intro k hk
          have hk' := ne_of_mem_erase (mem_of_mem_erase hk)
          simp [project,rowDims,Function.update_of_ne hk']
        rw [ht]
        simp [project,rowDims,mul_comm]
      rw [hC] at hP
      have hmp : (0:ℝ)<m j := by exact_mod_cast (hm j)
      have ht : (1/2:ℝ) ≤ (e j:ℝ)/(m j) := by
        apply (le_div_iff₀ hmp).mpr
        have hE2 : e j=m j-1 := hw.2.1
        have hwEq : e j+1=m j := by omega
        have hJ : (e j:ℝ)+1=(m j:ℝ) := by exact_mod_cast hwEq
        have hlarge : (2:ℝ)≤m j := by exact_mod_cast (show 2≤m j by omega)
        linarith
      exact (remove_pivot_first_discount hq ht (by unfold visibility; positivity) hP).trans (by norm_num)
  · norm_num

theorem two_savings_charge {Q : Finset (V → ℕ)} {m b : V → ℕ} {i : V} {h : ℕ}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j) (hb : ∀ j,1≤b j) (hbm : b≤m)
    (hmax : ∀ j,m j≤m i) (hq : visibility m i b < 1/(m i:ℝ)) (hi : 3≤m i)
    (hcap : ∀ j≠i, 1<m j → conditionalVisibility Q m i h ⟨j,m j-1⟩ ≤ 3/4) :
    loss Q m b i h ≤ -log (visibility m i b)-harmonic ((m i:ℝ)-1)/2 := by
  obtain ⟨j,l,hji,hli,hjl,hbj,hbl⟩ := two_shortened hm hb hbm hmax hq
  let A : Head V := ⟨j,m j-1⟩
  let B : Head V := ⟨l,m l-1⟩
  have ha : A∈lostHeads m b i := by
    apply mem_lost.mpr
    change j≠i ∧ b j≤m j-1 ∧ m j-1<m j
    have hp := hb j
    exact ⟨hji,by omega,by omega⟩
  have hb' : B∈lostHeads m b i := by
    apply mem_lost.mpr
    change l≠i ∧ b l≤m l-1 ∧ m l-1<m l
    have hp := hb l
    exact ⟨hli,by omega,by omega⟩
  have hAB : A≠B := fun h => hjl (congrArg Sigma.fst h)
  have hU : ∀ a∈lostHeads m b i,L Q m i h a ≤ U a :=
    fun _ ha => L_le_U hQ hm hb ha
  have hsave (a : Head V) (hmem : a∈lostHeads m b i)
      (hvis : conditionalVisibility Q m i h a ≤ 3/4) :
      harmonic ((m i:ℝ)-1)/4 ≤ U a-L Q m i h a := by
    have hk : (0:ℝ)<a.2 := by exact_mod_cast ((hb a.1).trans (mem_lost.mp hmem).2.1)
    have hka : (a.2:ℝ) ≤ (m i:ℝ)-1 := by
      have hh := (mem_lost.mp hmem).2.2.trans_le (hmax a.1)
      have hr : (a.2:ℝ)+1≤(m i:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hh)
      linarith
    have hh := harmonic_decreasing hk hka
    have hgap := mul_le_mul_of_nonneg_left (show (1/4:ℝ)≤1-conditionalVisibility Q m i h a by linarith)
      (harmonic_pos hk).le
    unfold U L
    linarith only [mul_le_mul_of_nonneg_right hh (show (0:ℝ)≤1/4 by norm_num),hgap]
  have hA := hsave A ha (hcap j hji (by have := hb j; omega))
  have hB := hsave B hb' (hcap l hli (by have := hb l; omega))
  have hres := FranklPivotProfiles.two_savings (lostHeads m b i) (L Q m i h) U ha hb' hAB hU
    (harmonic ((m i:ℝ)-1)) hA hB
  rwa [← loss_eq_lost_sum _ _ _ _ _ hb,sum_U hb hbm] at hres

end
end FranklV10PivotPricing
#print axioms FranklV10PivotPricing.two_savings_charge
#print axioms FranklV10PivotPricing.first_conditional_discount
