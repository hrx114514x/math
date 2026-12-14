import Suite.FranklV10Minimal
namespace FranklV10Plateau
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax FranklV10Minimal
open scoped Classical
noncomputable section

theorem budget_update_weight_at_zero (x c : ℕ → ℝ) (i j : ℕ) (t : ℝ) (hz : c i=0) :
    budget (Function.update x i t) c j =
      budget x c j + if j=i then t-x i else 0 := by
  have h : (∑ l ∈ range j, c l * Function.update x i t l) = ∑ l ∈ range j, c l * x l := by
    apply sum_congr rfl; intro l _
    by_cases he : l=i
    · subst l; simp [hz]
    · rw [Function.update_of_ne he]
  unfold budget
  rw [h]
  by_cases he : j=i
  · subst j
    rw [Function.update_self,if_pos rfl]
    ring
  · rw [Function.update_of_ne he,if_neg he,add_zero]

theorem no_raise_at_zero {n j : ℕ} {x c : ℕ → ℝ}
    (hopt : MinimalOptimizer n x c) (hj : j<n) (hz : c j=0)
    (ht : x j < t) (hb : budget x c j+(t-x j) ≤ 1) (ho' : ∀ i<j, t ≤ x i) : False := by
  have ⟨hx,ho,hc,hb₀⟩ := hopt.1
  let y := Function.update x j t
  have hf : Feasible n y c := by
    refine ⟨?_,?_,hc,?_⟩
    · intro i hi
      by_cases h : i=j
      · subst i; simpa [y] using (hx j hj).trans ht
      · simpa [y,Function.update_of_ne h] using hx i hi
    · intro a b hab
      by_cases ha : a=j
      · subst a
        by_cases hh : b=j
        · subst b; exact le_rfl
        · dsimp only [y]; rw [Function.update_self,Function.update_of_ne hh]
          exact (ho hab).trans ht.le
      · by_cases hh : b=j
        · subst b
          dsimp only [y]; rw [Function.update_self,Function.update_of_ne ha]
          exact ho' a (lt_of_le_of_ne hab ha)
        · dsimp only [y]; rw [Function.update_of_ne ha,Function.update_of_ne hh]
          exact ho hab
    · intro i hi
      dsimp only [y]; rw [budget_update_weight_at_zero _ _ _ _ _ hz]
      by_cases h : i=j
      · subst i; simpa using hb
      · simpa [h] using hb₀ i hi
  have hlog : (∑ i ∈ range n, log (x i)) < ∑ i ∈ range n, log (y i) := by
    apply sum_lt_sum
    · intro i _
      by_cases h : i=j
      · subst i
        simpa [y] using (log_lt_log (hx _ hj) ht).le
      · simp [y,Function.update_of_ne h]
    · refine ⟨j,mem_range.mpr hj,?_⟩
      simpa [y] using log_lt_log (hx _ hj) ht
  have hobj : objective n x c < objective n y c := by
    unfold objective
    exact add_lt_add_right (div_lt_div_of_pos_right hlog (by exact_mod_cast (show 0<n by omega))) _
  exact hobj.ne' (hopt.2 y c hf hobj.le).1

/-- The optimal positive row sequence has no independent decrease at a
zero coefficient whose own original prefix budget is slack. -/
theorem zero_coeff_plateau {n j : ℕ} {x c : ℕ → ℝ}
    (hopt : MinimalOptimizer n x c) (hj : j+1<n) (hz : c (j+1)=0)
    (hs : budget x c (j+1)<1) : x (j+1)=x j := by
  have ho := hopt.1.2.1
  apply le_antisymm (ho (by omega))
  by_contra! hn
  let t := min (x j) (x (j+1)+(1-budget x c (j+1)))
  have htl : x (j+1)<t := lt_min hn (by linarith)
  refine no_raise_at_zero hopt hj hz htl ?_ ?_
  · have h := min_le_right (x j) (x (j+1)+(1-budget x c (j+1)))
    change t ≤ _ at h
    linarith
  · intro i hi
    exact (min_le_left _ _).trans (ho (show i ≤ j by omega))

theorem first_coeff_pos {n : ℕ} {x c : ℕ → ℝ}
    (hopt : MinimalOptimizer n x c) (hn : 1<n) (hs : budget x c 0 < 1) : 0 < c 0 := by
  have hc := (hopt.1.2.2.1 0 (by omega)).1
  by_contra! h
  have hz : c 0=0 := le_antisymm h hc
  let t := x 0+(1-budget x c 0)
  exact no_raise_at_zero hopt (by omega : 0<n) hz (show x 0<t by dsimp [t]; linarith)
    (by dsimp [t]; linarith) (by intro i hi; omega)
end
end FranklV10Plateau
#print axioms FranklV10Plateau.zero_coeff_plateau
#print axioms FranklV10Plateau.first_coeff_pos
