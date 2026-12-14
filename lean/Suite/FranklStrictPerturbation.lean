import Suite.FranklPivotPrice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace FranklStrictPerturbation
open Finset Real
open scoped Classical
noncomputable section

def budget (x c : ℕ → ℝ) (j : ℕ) : ℝ :=
  x j + ∑ k ∈ range j, c k*x k

theorem budget_update (x c : ℕ → ℝ) (i j : ℕ) (t : ℝ) :
    budget x (Function.update c i t) j =
      budget x c j + if i<j then (t-c i)*x i else 0 := by
  unfold budget
  by_cases hi : i < j
  · rw [if_pos hi]
    have hm : i ∈ range j := mem_range.mpr hi
    rw [← (range j).sum_erase_add (fun k => Function.update c i t k * x k) hm,
      ← (range j).sum_erase_add (fun k => c k*x k) hm]
    rw [Function.update_self]
    have h : (∑ k ∈ (range j).erase i, Function.update c i t k * x k) =
        ∑ k ∈ (range j).erase i, c k*x k := by
      apply sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [h]
    ring
  · rw [if_neg hi,add_zero]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (by intro h; subst k; exact hi (mem_range.mp hk))]

theorem uniform_slack (S : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ k ∈ S, f k < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ k ∈ S, f k ≤ 1-d := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a T hna ih =>
    obtain ⟨d,hd,hT⟩ := ih (fun k hk => h k (mem_insert_of_mem hk))
    have ha : f a < 1 := h a (mem_insert_self ..)
    refine ⟨min d (1-f a), lt_min hd (sub_pos.mpr ha), ?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · linarith [min_le_right d (1-f k)]
    · linarith [hT k hk, min_le_left d (1-f a)]

def multiplier (x c : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ := 1+(t-c i)*x i

/-- Updating a coefficient before the earliest tight prefix gives the actual
affine envelope, and dividing all row weights by it is feasible again. -/
theorem affine_renormalization (n i : ℕ) (x c : ℕ → ℝ) (t : ℝ)
    (hB : ∀ j < n, budget x c j ≤ 1)
    (hslack : ∀ j < n, j ≤ i → budget x c j ≤ multiplier x c i t)
    (hT : ∃ j < n, i<j ∧ budget x c j = 1)
    (hM : 0 < multiplier x c i t) :
    (∀ j < n, budget (fun j => x j / multiplier x c i t) (Function.update c i t) j ≤ 1) ∧
      (∃ j < n, budget (fun j => x j / multiplier x c i t) (Function.update c i t) j = 1) := by
  have hs (j : ℕ) :
      budget (fun j => x j / multiplier x c i t) (Function.update c i t) j =
        budget x (Function.update c i t) j / multiplier x c i t := by
    unfold budget
    rw [add_div, sum_div]
    simp only [mul_div_assoc]
  constructor
  · intro j hj
    rw [hs,budget_update]
    apply (div_le_one hM).mpr
    by_cases h : i<j
    · rw [if_pos h]
      unfold multiplier
      linarith [hB j hj]
    · simpa [h] using hslack j hj (not_lt.mp h)
  · obtain ⟨j,hj,hij,hB⟩ := hT
    refine ⟨j,hj,?_⟩
    rw [hs,budget_update,if_pos hij,hB]
    exact div_self hM.ne'

def localPrice (U W t : ℝ) : ℝ := U*t-W*log (1-t)

/-- Strict local improvement of the precise scalar objective contribution
on either branch, once the positive affine prefix envelope is used. -/
theorem strict_branch_midpoint (A B U W l r : ℝ)
    (hB : 0 < B) (hW : 0 ≤ W) (hlr : l < r)
    (hl : 0 < A+B*l) (hr : 0 < A+B*r) (h₁ : l<1) (h₂ : r<1) :
    localPrice U W ((l+r)/2) - log (A+B*((l+r)/2)) <
      max (localPrice U W l - log (A+B*l)) (localPrice U W r - log (A+B*r)) := by
  let c := (l+r)/2
  have hf : A+B*l ≠ A+B*r := by
    exact ne_of_lt (add_lt_add_left (mul_lt_mul_of_pos_left hlr hB) A)
  have hh := strictConcaveOn_log_Ioi.2 (show A+B*l ∈ Set.Ioi 0 from hl)
    (show A+B*r ∈ Set.Ioi 0 from hr) hf (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hg := strictConcaveOn_log_Ioi.concaveOn.2 (show 1-l ∈ Set.Ioi (0:ℝ) from sub_pos.mpr h₁)
    (show 1-r ∈ Set.Ioi (0:ℝ) from sub_pos.mpr h₂)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simp only [smul_eq_mul] at hh hg
  rw [show 1/2*(A+B*l)+1/2*(A+B*r)=A+B*c by dsimp [c]; ring] at hh
  rw [show (1:ℝ)/2*(1-l)+1/2*(1-r)=1-c by dsimp [c]; ring] at hg
  have hgg := mul_le_mul_of_nonneg_left hg hW
  let L := localPrice U W l-log (A+B*l)
  let R := localPrice U W r-log (A+B*r)
  change localPrice U W c-log (A+B*c) < max L R
  apply lt_of_lt_of_le (b := (L+R)/2)
  · dsimp [L,R,localPrice,c] at *
    linarith
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    simpa only [← two_mul,mul_comm (2:ℝ)] using add_le_add (le_max_left L R) (le_max_right L R)

end
end FranklStrictPerturbation

#print axioms FranklStrictPerturbation.affine_renormalization
#print axioms FranklStrictPerturbation.strict_branch_midpoint
