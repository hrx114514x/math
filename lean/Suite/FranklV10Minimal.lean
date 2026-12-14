import Suite.FranklV10Truncate
namespace FranklV10Minimal
open Finset FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax
  FranklV10Erasure FranklV10Truncate
open scoped Classical
noncomputable section

def Feasible (n : ℕ) (x c : ℕ → ℝ) : Prop :=
  (∀ j<n, 0 < x j) ∧ Antitone x ∧
  (∀ j<n-1, 0 ≤ c j ∧ c j ≤ 1) ∧
  (∀ j<n, budget x c j ≤ 1)

def support (n : ℕ) (c : ℕ → ℝ) : Finset ℕ := (range (n-1)).filter (fun j => 0 < c j)

def MinimalOptimizer (n : ℕ) (x c : ℕ → ℝ) : Prop :=
  Feasible n x c ∧ ∀ y d, Feasible n y d → objective n x c ≤ objective n y d →
    objective n y d = objective n x c ∧ (support n c).card ≤ (support n d).card

theorem erase_support (n k : ℕ) (c : ℕ → ℝ) :
    support n (Function.update c k 0) = (support n c).erase k := by
  ext j
  by_cases h : j=k
  · subst j; simp [support]
  · simp [support,Function.update_of_ne h,h]

theorem truncate_support (n k : ℕ) (c : ℕ → ℝ) :
    support n (truncateC c k) = (support n c).filter (fun j => j<k) := by
  ext j
  by_cases h : j < k
  · simp [support,truncateC,h]
  · simp [support,truncateC,h]

theorem truncate_feasible {n k : ℕ} {x c : ℕ → ℝ}
    (hf : Feasible n x c) :
    Feasible n (truncateX x k) (truncateC c k) := by
  obtain ⟨hx,ho,hc,hb⟩ := hf
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    exact hx _ ((min_le_left _ _).trans_lt hj)
  · intro i j hij
    exact ho (min_le_min_right _ hij)
  · intro j hj
    by_cases h : j < k
    · simpa [truncateC,h] using hc j hj
    · simp [truncateC,h]
  · intro j hj
    rw [budget_truncate]
    exact hb _ ((min_le_left _ _).trans_lt hj)

theorem tight_coeff_zero {n k : ℕ} {x c : ℕ → ℝ}
    (hopt : MinimalOptimizer n x c) (hk : k<n-1) (ht : budget x c k=1) : c k=0 := by
  obtain ⟨⟨hx,ho,hc,hb⟩,hm⟩ := hopt
  obtain ⟨hclt,hf⟩ := erase_feasible n k x c hk hx ho hc hb ht
  have hmin := (hm _ _ hf (erase_objective n k x c hk hx hclt)).2
  rw [erase_support] at hmin
  by_contra hne
  have hp : 0 < c k := lt_of_le_of_ne (hc _ hk).1 (Ne.symm hne)
  have hm : k ∈ support n c := by simp [support,hk,hp]
  exact (not_lt_of_ge hmin) (card_erase_lt_of_mem hm)

/-- Tight prefix kills every later positive coefficient in an optimizer:
an actual formal induction step, with the smaller-dimensional scalar
inequality as its only inductive hypothesis. -/
theorem no_positive_coeff_after_tight {n k : ℕ} {x c : ℕ → ℝ}
    (hopt : MinimalOptimizer n x c) (hk : k<n-1) (ht : budget x c k=1)
    (ih : ∀ y d, Feasible (n-(k+1)) y d → objective (n-(k+1)) y d ≤ 0) :
    ∀ j, k ≤ j → j<n-1 → c j=0 := by
  have hc0 := tight_coeff_zero hopt hk ht
  obtain ⟨hf,hm⟩ := hopt
  obtain ⟨hx,ho,hc,hb⟩ := hf
  have hsmall := ih _ _ (suffix_feasible n k x c hk hx ho hc hb ht hc0)
  have hmin := (hm _ _ (truncate_feasible ⟨hx,ho,hc,hb⟩) (truncate_objective n k x c hk hx hc hc0 hsmall)).2
  rw [truncate_support] at hmin
  intro j hj hji
  by_cases hne : c j = 0
  · exact hne
  exfalso
  have hp : 0 < c j := lt_of_le_of_ne (hc _ hji).1 (Ne.symm hne)
  have hs : j ∈ support n c := by simp [support,hji,hp]
  have he : ((support n c).filter (fun i => i<k)) ⊂ support n c := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset _ _,?_⟩
    intro h
    have hmem : j ∈ ((support n c).filter (fun i => i<k)) := by rw [h]; exact hs
    exact (not_lt_of_ge hj) (mem_filter.mp hmem).2
  exact (not_lt_of_ge hmin) (card_lt_card he)
end
end FranklV10Minimal
#print axioms FranklV10Minimal.tight_coeff_zero
#print axioms FranklV10Minimal.no_positive_coeff_after_tight
