import Suite.FranklV10PivotPricing

namespace FranklV10FullGrid
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10HeadAccounting
  FranklPivotPrice FranklV10ActualPivot FranklV10Loss FranklV10PivotPricing
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def Easy (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) : Prop :=
  (m i=3 ∧ 1/2≤q Q m i 1) ∨
    (m i≠3 ∧ (¬ available Q ⟨i,m i-1⟩ ∨ 1/(m i:ℝ)≤q Q m i (m i-2)))

theorem pivot_pay_of_pointwise {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V}
    (h : ∀ j<m i-1, harmonic ((j:ℝ)+1)*q Q m i j ≤
      charge (m i) ((j:ℝ)+1) (pivotC Q m i j)) :
    pivotW Q m i ≤ ∑ j ∈ range (m i-1), charge (m i) ((j:ℝ)+1) (pivotC Q m i j) := by
  unfold pivotW
  exact sum_le_sum (fun j hj => h j (mem_range.mp hj))

theorem price_if_missing {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V} {h : ℕ}
    (ha : ¬ available Q ⟨i,h+1⟩) :
    harmonic ((h:ℝ)+1)*q Q m i h ≤ charge (m i) ((h:ℝ)+1) (pivotC Q m i h) := by
  rw [q_not_available ha]
  have hs : h∉pivotSet Q m i := fun h => ha (mem_filter.mp h).2
  simp [pivotC,hs,charge]

theorem price_terminal_large {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j) (hi : 1<m i)
    (hq : 1/(m i:ℝ)≤q Q m i (m i-2)) :
    harmonic (((m i-2:ℕ):ℝ)+1)*q Q m i (m i-2) ≤
      charge (m i) (((m i-2:ℕ):ℝ)+1) (pivotC Q m i (m i-2)) := by
  have hp := witness_bound_pair hQ hm (i:=i) (h:=m i-2) (by omega)
  have hi' : (1:ℝ)<m i := by exact_mod_cast hi
  have he : (((m i-2:ℕ):ℝ)+1)=(m i:ℝ)-1 := by
    have he' : (↑(m i-2):ℝ)+1+1=(m i:ℝ) := by
      exact_mod_cast (show (m i-2)+1+1=m i by omega)
    linarith
  rw [he,charge_terminal_linear hi' (hq.trans hp.2) (pivotC_bounds Q m i (m i-2)).2]
  exact mul_le_mul_of_nonneg_left hp.2 (harmonic_pos (by linarith)).le

theorem price_regular {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V} {h : ℕ}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j) (hi : 4≤m i) (hh : h<m i-2) :
    harmonic ((h:ℝ)+1)*q Q m i h ≤ charge (m i) ((h:ℝ)+1) (pivotC Q m i h) := by
  have hp := witness_bound_pair hQ hm (i:=i) (h:=h) (by omega)
  have hi' : (4:ℝ)≤m i := by exact_mod_cast hi
  have he : ((h:ℝ)+1)=1 ∨ 2≤((h:ℝ)+1) := by
    by_cases h0 : h=0
    · simp [h0]
    · right
      exact_mod_cast (show 2≤h+1 by omega)
  have hle : (h:ℝ)+1 ≤ (m i:ℝ)-2 := by
    have hh' : (h:ℝ)+1+2 ≤ (m i:ℝ) := by exact_mod_cast (show h+1+2≤m i by omega)
    linarith
  rw [charge_regular_linear hi' he hle (pivotC_bounds Q m i h).1 (pivotC_bounds Q m i h).2]
  exact mul_le_mul_of_nonneg_left hp.2 (harmonic_pos (by positivity)).le

theorem easy_pays {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j) (hi : 1<m i) (hE : Easy Q m i) :
    (pivotW Q m i ≤ ∑ h ∈ range (m i-1), charge (m i) ((h:ℝ)+1) (pivotC Q m i h)) ∨
      (m i=3 ∧ 1/2≤pivotC Q m i 1 ∧ pivotW Q m i ≤
        harmonic 1*pivotC Q m i 0 + harmonic 2*pivotC Q m i 1) := by
  rcases hE with ⟨he,hq⟩ | ⟨he,hq|hq⟩
  · have h₀ := witness_bound_pair hQ hm (i:=i) (h:=0) (by omega)
    have h₁ := witness_bound_pair hQ hm (i:=i) (h:=1) (by omega)
    refine Or.inr ⟨he,hq.trans h₁.2,?_⟩
    unfold pivotW
    rw [he]
    norm_num [sum_range_succ]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀.2 (harmonic_pos (by norm_num)).le)
      (mul_le_mul_of_nonneg_left h₁.2 (harmonic_pos (by norm_num)).le)
  · apply Or.inl
    apply pivot_pay_of_pointwise
    intro h hh
    by_cases ht : h=m i-2
    · subst h
      apply price_if_missing
      rwa [show m i-2+1=m i-1 by omega]
    · exact price_regular hQ hm (by omega) (by omega)
  · apply Or.inl
    apply pivot_pay_of_pointwise
    intro h hh
    by_cases ht : h=m i-2
    · subst h; exact price_terminal_large hQ hm hi hq
    · exact price_regular hQ hm (by omega) (by omega)

theorem no_easy_terminal_cap {Q : Finset (V → ℕ)} {m : V → ℕ}
    (hno : ∀ i,1<m i → ¬ Easy Q m i) :
    ∀ j,1<m j → maximalVisibility Q m j (m j-1) ≤ 1/2 := by
  intro j hj
  have he : m j-2+1=m j-1 := by omega
  have hneq : q Q m j (m j-2) = maximalVisibility Q m j (m j-1) := by simp [q,he]
  by_cases h : m j=3
  · have heq : q Q m j 1 = maximalVisibility Q m j (m j-1) := by simp [q,h]
    have hn := fun hh => hno j hj (Or.inl ⟨h,hh⟩)
    rw [heq] at hn
    exact (lt_of_not_ge hn).le
  · have hn := fun hh => hno j hj (Or.inr ⟨h,Or.inr hh⟩)
    rw [hneq] at hn
    exact (lt_of_not_ge hn).le.trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast (show 2≤m j by omega)))

theorem longest_pays {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V}
    (hQ : ∀ e∈Q,admissible m e) (hm : ∀ j,1≤m j)
    (hi : 3≤m i) (hmax : ∀ j,m j≤m i)
    (hcap : ∀ j,1<m j → maximalVisibility Q m j (m j-1) ≤ 1/2) :
    pivotW Q m i ≤ ∑ h ∈ range (m i-1), charge (m i) ((h:ℝ)+1) (pivotC Q m i h) := by
  apply pivot_pay_of_pointwise
  intro h hh
  by_cases ha : available Q ⟨i,h+1⟩
  · have hw := chooseWitness_spec (m := m) ha
    let b := pivotWitness Q m i h
    have hB := hQ _ hw.1
    have hb : ∀ j,1≤b j := fun j => (hB j).1
    have hbm : b≤m := fun j => (hB j).2
    have hV : q Q m i h=visibility m i b := hw.2.2
    have hpos := visibility_pos hb hbm i
    have hs : h∈pivotSet Q m i := mem_filter.mpr ⟨mem_range.mpr hh,ha⟩
    have hC : pivotC Q m i h = exp (-loss Q m b i h) := by simp [pivotC,hs,b]
    have hCle := (pivotC_bounds Q m i h).2
    by_cases ht : h=m i-2
    · by_cases hgood : 1/(m i:ℝ) ≤ q Q m i h
      · subst h; exact price_terminal_large hQ hm (by omega) hgood
      · have hq : visibility m i b < 1/(m i:ℝ) := by rwa [← hV,lt_iff_not_ge]
        have he : (h:ℝ)+1=(m i:ℝ)-1 := by
          have hx : (h:ℝ)+1+1=(m i:ℝ) := by exact_mod_cast (show h+1+1=m i by omega)
          linarith
        have hmi : (0:ℝ)<m i := by exact_mod_cast (hm i)
        have hfrac : (2/3:ℝ) ≤ ((h+1:ℕ):ℝ)/(m i) := by
          apply (le_div_iff₀ hmi).mpr
          have hi' : (3:ℝ)≤m i := by exact_mod_cast hi
          push_cast; linarith
        have hl := two_savings_charge hQ hm hb hbm hmax hq hi
          (fun j hj hjm => terminal_conditional_discount (h:=h) hj hm hQ hfrac (hcap j hjm))
        rw [hV,he]
        exact terminal_charge (by exact_mod_cast (show 1<m i by omega)) hpos.le hCle
          (by rw [hC]; exact exp_boost_of_loss hpos hl)
    · by_cases hlarge : 4≤m i
      · exact price_regular hQ hm hlarge (by omega)
      · have hmi : m i=3 := by omega
        have h₀ : h=0 := by omega
        subst h
        have hqC := (witness_bound_pair hQ hm (i:=i) (h:=0) (by omega)).2
        by_cases hgood : 1/10≤q Q m i 0
        · norm_num [hmi]
          rw [charge_first3_linear (hgood.trans hqC) hCle]
          exact mul_le_mul_of_nonneg_left hqC (harmonic_pos (by norm_num)).le
        · have hq : visibility m i b < 1/(m i:ℝ) := by
            rw [← hV,hmi]
            exact (lt_of_not_ge hgood).trans (by norm_num)
          have hS := two_savings_charge hQ hm hb hbm hmax hq hi
            (fun j hj hjm => first_conditional_discount hj hm hmi hjm hQ (hcap j hjm) (lt_of_not_ge hgood).le)
          rw [hV,hmi]
          rw [hmi] at hS
          norm_num at hS ⊢
          exact first3_charge hpos.le hCle (by rw [hC]; exact exp_boost_of_loss hpos hS)
  · exact price_if_missing ha

/-- Original Theorem 1 for arbitrary finite collections of simultaneous
vector threshold queries on arbitrary products of positive finite chains. -/
theorem full_grid_harmonic (Q : Finset (V → ℕ)) (m : V → ℕ)
    (hm : ∀ j,1≤m j) (hQ : ∀ e∈Q,admissible m e) :
    harmonicScore Q m ≤ log ((grid m).image (answers Q)).card := by
  let n := (univ.filter (fun j => 1<m j)).card
  suffices h : ∀ k : ℕ, ∀ (b : V → ℕ) (S : Finset (V → ℕ)),
    (univ.filter (fun j => 1<b j)).card=k → (∀ j,1≤b j) →
    (∀ e∈S,admissible b e) → harmonicScore S b ≤ log ((grid b).image (answers S)).card
  · exact h n m Q rfl hm hQ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b S hk hB hS
    have hInd (d : V → ℕ) (T : Finset (V → ℕ))
      (hcard : (univ.filter (fun j => 1<d j)).card < (univ.filter (fun j => 1<b j)).card)
      (hd : ∀ j,1≤d j) (hT : ∀ e∈T,admissible d e) :
      harmonicScore T d ≤ log ((grid d).image (answers T)).card :=
        ih _ (hcard.trans_eq hk) _ _ rfl hd hT
    by_cases h₂ : ∀ j,b j≤2
    · exact FranklV10BinaryGrid.binary_grid_harmonic hB h₂ hS
    push_neg at h₂
    obtain ⟨j,hj⟩ := h₂
    by_cases he : ∃ i,1<b i ∧ Easy S b i
    · obtain ⟨i,hi,hE⟩ := he
      exact ordinary_pivot_from_induction S b i hB hi hS hInd (easy_pays hS hB hi hE)
    · have hn : ∀ i,1<b i → ¬Easy S b i := fun i hi h => he ⟨i,hi,h⟩
      obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset V) b ⟨j,mem_univ j⟩
      have hmax : ∀ l,b l≤b i := fun l => hi l (mem_univ l)
      have hip : 3≤b i := (Nat.succ_le_of_lt hj).trans (hmax j)
      exact ordinary_pivot_from_induction S b i hB (by omega) hS hInd
        (Or.inl (longest_pays hS hB hip hmax (no_easy_terminal_cap hn)))

end
end FranklV10FullGrid
#print axioms FranklV10FullGrid.full_grid_harmonic
