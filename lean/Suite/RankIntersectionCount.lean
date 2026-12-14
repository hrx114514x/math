import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace PPTRank
open scoped BigOperators

/-- Pure arithmetic part of the critical-rank spanning fact in five-last.tex.
If all first directions were contained in a hyperplane, the two indicated
excess-intersection counts would hold. This lemma shows that the counts
cannot coexist. It deliberately does not assume or prove the Chern counts. -/
theorem incompatible_intersection_counts {ι : Type*} (I : Finset ι)
    (m b : ℕ) (hm : 3 ≤ m) (hb : 2 ≤ b)
    (k : ι → ℕ) (hk : ∀ i ∈ I, 1 ≤ k i ∧ k i < b)
    (large : (∑ i ∈ I, (m + k i - 2).choose (m - 1)) =
      (m + b - 2).choose (m - 1))
    (small : (∑ i ∈ I, (m + k i - 3).choose (m - 2)) ≤
      (m + b - 3).choose (m - 2)) : False := by
  classical
  let f (q : ℕ) := (m + q - 3).choose (m - 2)
  let g (q : ℕ) := (m + q - 2).choose (m - 1)
  have ratio (q : ℕ) (hq : 0 < q) : g q * (m - 1) = (m + q - 2) * f q := by
    unfold f g
    have h₁ : m + q - 3 + 1 = m + q - 2 := by omega
    have h₂ : m - 2 + 1 = m - 1 := by omega
    simpa only [Nat.succ_eq_add_one,h₁,h₂] using
      (Nat.succ_mul_choose_eq (m + q - 3) (m - 2)).symm
  have fpos (q : ℕ) (hq : 0 < q) : 0 < f q :=
    Nat.choose_pos (by omega)
  have gpos (q : ℕ) (hq : 0 < q) : 0 < g q :=
    Nat.choose_pos (by omega)
  have hn : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at large
    exact (Nat.ne_of_gt (gpos b (by omega))) large.symm
  change (∑ i ∈ I, g (k i)) = g b at large
  change (∑ i ∈ I, f (k i)) ≤ f b at small
  have hx : (∑ i ∈ I, g (k i) * (m - 1)) <
      ∑ i ∈ I, (m + b - 2) * f (k i) := by
    obtain ⟨i,hi⟩ := hn
    have per (j : ι) (hj : j ∈ I) :
        g (k j) * (m - 1) < (m + b - 2) * f (k j) := by
      rw [ratio _ (hk j hj).1]
      exact Nat.mul_lt_mul_of_pos_right (by have hh := (hk j hj).2; omega)
        (fpos _ (hk j hj).1)
    exact Finset.sum_lt_sum (fun j hj => (per j hj).le) ⟨i,hi,per i hi⟩
  rw [← Finset.sum_mul, large, ratio b (by omega), ← Finset.mul_sum] at hx
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ small)) hx

#print axioms incompatible_intersection_counts

/-- Resolves the noncollinearity inequality in three-by-n.tex,
after multiplicity and per-line bounds are known. -/
theorem count_forces_noncollinear {ι : Type*} (I : Finset ι)
    (n : ℕ) (hn : 0 < n) (k : ι → ℕ) (hk : ∀ i ∈ I, k i < n)
    (count : (∑ i ∈ I, (k i + 1).choose 2) = (n + 1).choose 2) :
    n < ∑ i ∈ I, k i := by
  have dbl (q : ℕ) : (q + 1).choose 2 * 2 = (q+1)*q := by
    simpa only [Nat.succ_eq_add_one,Nat.choose_one_right] using
      (Nat.succ_mul_choose_eq q 1).symm
  have h := Finset.sum_le_sum (s := I)
    (f := fun i => (k i + 1).choose 2 * 2) (g := fun i => n * k i)
    (fun i hi => by
      change (k i + 1).choose 2 * 2 ≤ n * k i
      rw [dbl]
      exact Nat.mul_le_mul_right _ (hk i hi))
  rw [← Finset.sum_mul, count, dbl, ← Finset.mul_sum] at h
  rw [mul_comm (n+1) n] at h
  exact Nat.lt_of_succ_le ((Nat.le_of_mul_le_mul_left h hn))

/-- Resolves the final occupied-direction count from the angle identity
in three-by-n.tex once every occupied contribution is strictly below its
common cap (the geometric no-saturation theorem is not assumed proved). -/
theorem at_least_k_plus_two_directions {ι : Type*} {k : ℕ} {c : ℝ}
    (I : Finset ι) (f : ι → ℝ) (hc : 0 < c)
    (hcap : ∀ i ∈ I, f i < c)
    (htotal : (∑ i ∈ I, f i) = (k+1 : ℕ) * c) : k+2 ≤ I.card := by
  have hpos : 0 < ((k+1 : ℕ) : ℝ) * c := by positivity
  have hne : I.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at htotal
    linarith
  obtain ⟨i,hi⟩ := hne
  have hs := Finset.sum_lt_sum (s := I) (f := f) (g := fun _ => c)
    (fun j hj => (hcap j hj).le) ⟨i,hi,hcap i hi⟩
  rw [htotal, Finset.sum_const, nsmul_eq_mul] at hs
  have hh := (mul_lt_mul_right hc).mp hs
  exact_mod_cast hh
#print axioms count_forces_noncollinear
#print axioms at_least_k_plus_two_directions
end PPTRank
