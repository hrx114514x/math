import Mathlib.Tactic
import Mathlib.Data.Matrix.Mul

open scoped Matrix BigOperators
namespace PPTBlock

variable {S : Type*} [Semiring S] {m : ℕ}
abbrev Block (m : ℕ) (S : Type*) := Matrix (Fin (m+1)) (Fin (m+1)) S

/-- In an ordered transition matrix with no jump larger than one, an n-step
transition cannot advance over n indices. -/
theorem no_jump (M : Block m S)
    (hM : ∀ i j : Fin (m+1), i.val+1 < j.val → M i j = 0)
    (n : ℕ) (i j : Fin (m+1)) (h : i.val+n < j.val) :
    (M^n) i j = 0 := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro he
    subst j
    omega
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i.val+n < k.val
    · rw [ih i k hk, zero_mul]
    · rw [hM k j (by omega), mul_zero]

/-- The outermost reachable block at the next time is the product of its
unique predecessor block and the last forward transition. -/
theorem forward_corner (M : Block m S)
    (hM : ∀ i j : Fin (m+1), i.val+1 < j.val → M i j = 0)
    (n : ℕ) (i k j : Fin (m+1))
    (hk : k.val = i.val+n) (hj : j.val = k.val+1) :
    (M^(n+1)) i j = (M^n) i k * M k j := by
  rw [pow_succ, Matrix.mul_apply]
  refine Finset.sum_eq_single k ?_ (by simp)
  intro l _ hl
  have hne : l.val ≠ k.val := fun he => hl (Fin.ext he)
  by_cases hlk : l.val < k.val
  · rw [hM l j (by omega), mul_zero]
  · rw [no_jump M hM n i l (by omega), zero_mul]

/-- All non-frontier entries of a block power lie in a two-sided additive
class, provided every individual non-forward block lies in that class.
In the manuscript the class is the cone of entanglement-breaking maps. -/
theorem nonfrontier_good (M : Block m S) (Good : S → Prop)
    (hzero : Good 0)
    (hadd : ∀ a b, Good a → Good b → Good (a+b))
    (hleft : ∀ a b, Good a → Good (a*b))
    (hright : ∀ a b, Good b → Good (a*b))
    (hM : ∀ i j : Fin (m+1), j.val ≠ i.val+1 → Good (M i j))
    (n : ℕ) (i j : Fin (m+1)) (hn : j.val ≠ i.val+n) :
    Good ((M^n) i j) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    · exact hzero
    · intro h; subst j; omega
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum (s : Finset (Fin (m+1)))
        (hs : ∀ k ∈ s, Good ((M^n) i k * M k j)) :
        Good (∑ k ∈ s, (M^n) i k * M k j) := by
      induction s using Finset.induction with
      | empty => simpa using hzero
      | insert k s hk ihs =>
        rw [Finset.sum_insert hk]
        exact hadd _ _ (hs k (Finset.mem_insert_self _ _))
          (ihs fun l hl => hs l (Finset.mem_insert_of_mem hl))
    apply hsum
    intro k _
    by_cases hk : k.val = i.val+n
    · exact hright _ _ (hM k j (by omega))
    · exact hleft _ _ (ih i k hk)

theorem next_good (M : Block m S) (Good : S → Prop)
    (hzero : Good 0)
    (hadd : ∀ a b, Good a → Good b → Good (a+b))
    (hleft : ∀ a b, Good a → Good (a*b))
    (hright : ∀ a b, Good b → Good (a*b))
    (hM : ∀ i j : Fin (m+1), j.val ≠ i.val+1 → Good (M i j))
    (i j : Fin (m+1)) :
    Good ((M^(m+1)) i j) := by
  apply nonfrontier_good M Good hzero hadd hleft hright hM
  have hj := j.isLt
  omega

#print axioms forward_corner
#print axioms next_good
end PPTBlock
