import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The finite path-algebra step of `supplements/pratt/pratt.tex`, §6.
    These are the summation / truncation consequences of the three sieve
    estimates, which are not asserted in this file. The kernel entry is the
    total nonnegative weight of *all* blocks joining its two labels. -/

namespace Pratt
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Row mass of all paths containing at most n blocks, including the empty
    path. Distinct blocks with the same endpoints contribute separately
    through their total mass in K. -/
noncomputable def blockMass (K : α → α → ℝ) : ℕ → α → ℝ
  | 0, _ => 1
  | n+1, q => 1 + ∑ r, K q r * blockMass K n r

theorem blockMass_nonneg (K : α → α → ℝ)
    (hK : ∀ q r, 0 ≤ K q r) (n : ℕ) (q : α) :
    0 ≤ blockMass K n q := by
  induction n generalizing q with
  | zero => simp [blockMass]
  | succ n ih =>
    rw [blockMass]
    exact add_nonneg zero_le_one
      (Finset.sum_nonneg (fun r _ => mul_nonneg (hK q r) (ih r)))

/-- The half-row-bound yields the paper's factor 2 uniformly in every
    finite truncation. No convergence hypotheses are needed. -/
theorem blockMass_le_two (K : α → α → ℝ)
    (hK : ∀ q r, 0 ≤ K q r) (hrow : ∀ q, ∑ r, K q r ≤ 1 / 2)
    (n : ℕ) (q : α) : blockMass K n q ≤ 2 := by
  induction n generalizing q with
  | zero => simp [blockMass]
  | succ n ih =>
    rw [blockMass]
    have hh : ∑ r, K q r * blockMass K n r ≤ ∑ r, K q r * 2 :=
      Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (ih r) (hK q r))
    rw [← Finset.sum_mul] at hh
    linarith [hrow q]

/-- Initial tiny runs feed the block kernel; weighting by an initial measure
    and summing over all root labels preserves its row estimate. -/
theorem allPathsMass_le (K A : α → α → ℝ) (w B : α → ℝ)
    (hK : ∀ q r, 0 ≤ K q r) (hrow : ∀ q, ∑ r, K q r ≤ 1 / 2)
    (hA : ∀ q r, 0 ≤ A q r) (hArow : ∀ q, ∑ r, A q r ≤ B q)
    (hw : ∀ q, 0 ≤ w q) (n : ℕ) :
    ∑ q, w q * (∑ r, A q r * blockMass K n r) ≤ 2 * ∑ q, w q * B q := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun q _ => ?_)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw q)
  calc
    _ ≤ ∑ r, A q r * 2 := Finset.sum_le_sum (fun r _ =>
      mul_le_mul_of_nonneg_left (blockMass_le_two K hK hrow n r) (hA q r))
    _ = (∑ r, A q r) * 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ B q * 2 := mul_le_mul_of_nonneg_right (hArow q) (by norm_num)
    _ = 2 * B q := mul_comm _ _

/-- A path of length at least J contributes at least t^J times its
    endpoint weight. Choose one witness per unique exceptional endpoint;
    the mass of all paths dominates their sum even when there are mergers. -/
theorem badTopMass_le [DecidableEq α] {β : Type*} [DecidableEq β]
    (paths : Finset β) (endpoint : β → α) (len : β → ℕ)
    (w : α → ℝ) (t : ℝ) (J : ℕ) (ht : 1 ≤ t) (hw : ∀ p, 0 ≤ w p) :
    let bad := (paths.filter (fun x => J ≤ len x)).image endpoint
    t ^ J * (∑ p ∈ bad, w p) ≤ ∑ x ∈ paths, t ^ len x * w (endpoint x) := by
  classical
  dsimp only
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ paths.filter (fun x => J ≤ len x), t ^ J * w (endpoint x) :=
      Finset.sum_image_le_of_nonneg (g := endpoint) (f := fun p => t ^ J * w p) (fun p _ => mul_nonneg (by positivity) (hw p))
    _ ≤ ∑ x ∈ paths.filter (fun x => J ≤ len x), t ^ len x * w (endpoint x) := by
      refine Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right ?_ (hw _))
      exact pow_le_pow_right₀ ht ((Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ paths, t ^ len x * w (endpoint x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => mul_nonneg (by positivity) (hw _))

#print axioms blockMass_le_two
#print axioms allPathsMass_le
#print axioms badTopMass_le
end Pratt
