import Suite.PPTV23ReversibleWalkMass
import Suite.PPTV23ReversibleDiscreteShortest

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

theorem pathMass_rows_bounded {I : Type} [Fintype I] [DecidableEq I]
    (a : I→I→ℝ) (r : ℝ) (ap : ∀ i j,0≤a i j)
    (rows : ∀ i,∑ j,a i j≤r) (rr : 0≤r) (n : ℕ) (i : I) :
    (∑ j,pathMass a n i j)≤r^n := by
  have pp (n k) := (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) n i k).1
  induction n with
  | zero => simp [pathMass]
  | succ n ih =>
    simp only [pathMass]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    calc
      _ ≤ ∑ k,r*pathMass a n i k :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (rows k) (pp n k))
      _ = r*(∑ k,pathMass a n i k) := (Finset.mul_sum ..).symm
      _ ≤ r*r^n := mul_le_mul_of_nonneg_left ih rr
      _ = r^(n+1) := (pow_succ' _ _).symm

theorem pathMass_entry_bounded {I : Type} [Fintype I] [DecidableEq I]
    (a : I→I→ℝ) (r : ℝ) (ap : ∀ i j,0≤a i j)
    (rows : ∀ i,∑ j,a i j≤r) (rr : 0≤r) (n : ℕ) (i j : I) :
    pathMass a n i j≤r^n := by
  apply le_trans _ (pathMass_rows_bounded a r ap rows rr n i)
  exact Finset.single_le_sum (f := pathMass a n i)
    (fun k _ => (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) n i k).1) (Finset.mem_univ j)

variable {N : ℕ}
local notation "I" => Fin (N+1)

theorem ordinary_pathMass_no_shortcut (a : I→I→ℝ)
    (zero : ∀ i j,i.val+1<j.val → a i j=0) (n : ℕ) (i j : I)
    (far : i.val+n<j.val) : pathMass a n i j=0 := by
  induction n generalizing j with
  | zero =>
    have h : i≠j := fun e => by subst j; omega
    simp [pathMass,h]
  | succ n ih =>
    rw [pathMass]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : k.val+1<j.val
    · simp [zero k j e]
    · simp [ih k (by omega)]

theorem ordinary_pathMass_shortest (a : I→I→ℝ) (w : ℝ)
    (zero : ∀ i j,i.val+1<j.val → a i j=0)
    (n : ℕ) (i j : I) (dist : i.val+n=j.val)
    (edge : ∀ k l : I, i.val ≤ k.val → k.val+1=l.val → l.val ≤ j.val → a k l=w) :
    pathMass a n i j=w^n := by
  induction n generalizing j with
  | zero =>
    have h : i=j := Fin.ext (by omega)
    simp [pathMass,h]
  | succ n ih =>
    let k : I := ⟨i.val+n,by have e := j.isLt; omega⟩
    rw [pathMass,Finset.sum_eq_single k]
    · rw [edge k j (by dsimp [k]; omega) (by dsimp [k]; omega) le_rfl,
        ih k rfl (fun u v a h b => edge u v a h (by dsimp [k] at b; omega)),pow_succ']
    · intro l _ lh
      have lhe : l.val≠i.val+n := fun e => lh (Fin.ext e)
      by_cases le : l.val < i.val+n
      · simp [zero l j (by omega)]
      · simp [ordinary_pathMass_no_shortcut a zero n i l (by omega)]
    · intro h
      exact (h (Finset.mem_univ k)).elim

#print axioms pathMass_entry_bounded
#print axioms ordinary_pathMass_shortest
end
end LeanSuite.PPTSlot
