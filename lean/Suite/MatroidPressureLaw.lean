import Suite.MatroidBlockRanks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace MatroidPressure
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def eventWeight (r : Row) (s : Finset Elem) : ℕ :=
  if s.card = 0 then 0
  else if r.val % 129 < 3 then
    let h := (s.filter fun e : Elem => e.val < 72).card
    if s.card = 1 ∧ h = 1 then 2835
    else if s.card = 2 ∧ h = 1 then 795
    else if s.card = 2 ∧ h = 0 then 470
    else 0
  else if s.card = 1 then (∑ e ∈ s, demand e.val) * 300
  else 0

def totalEventWeight (r : Row) : ℕ :=
  ∑ s ∈ (fullRow r).powerset, eventWeight r s

def probNumerator (r : Row) (s : Finset Elem) : ℕ :=
  if s = ∅ then 189378 - totalEventWeight r else eventWeight r s

def localPM (r : Row) (s : Finset Elem) : ℚ :=
  (probNumerator r s : ℚ) / 189378

def inClosure (r : Row) (s : Finset Elem) (e : Elem) : Prop :=
  localRank r (insert e s) = localRank r s

instance (r : Row) (s : Finset Elem) (e : Elem) : Decidable (inClosure r s e) :=
  inferInstanceAs (Decidable (localRank r (insert e s) = localRank r s))

theorem localLaw_weights (r : Row) :
    (∑ s ∈ (fullRow r).powerset, probNumerator r s) = 189378 ∧
    ((fullRow r).powerset.filter (fun s => 0 < probNumerator r s ∧ localRank r s ≠ s.card)) = ∅ :=
by
  revert r
  native_decide

theorem localLaw_counts (r : Row) :
    ((fullRow r).filter fun e =>
      (∑ s ∈ (fullRow r).powerset.filter (fun s => e ∈ s), probNumerator r s) ≠ 300 * demand e.val ∨
      (∑ s ∈ (fullRow r).powerset.filter (fun s => inClosure r s e), probNumerator r s) ≠
        1890 * localPressure ⟨r.val % 129, Nat.mod_lt _ (by decide)⟩ e.val) = ∅ :=
by
  revert r
  native_decide

theorem local_law (r : Row) :
    (∀ s, 0 ≤ localPM r s) ∧
    (∑ s ∈ (fullRow r).powerset, localPM r s) = 1 ∧
    (∀ s ⊆ fullRow r, 0 < localPM r s → localRank r s = s.card) ∧
    (∀ e ∈ fullRow r,
      (∑ s ∈ (fullRow r).powerset.filter (fun s => e ∈ s), localPM r s) = x e / (501/100) ∧
      (501/100 : ℚ) * (∑ s ∈ (fullRow r).powerset.filter (fun s => inClosure r s e), localPM r s) =
        (localPressure ⟨r.val % 129, Nat.mod_lt _ (by decide)⟩ e.val : ℚ) / 20) := by
  refine ⟨fun s => by unfold localPM; positivity, ?_, ?_, ?_⟩
  · simp only [localPM, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, (localLaw_weights r).1]
    norm_num
  · intro s hsub hp
    by_contra h
    have hp' : 0 < probNumerator r s := by
      unfold localPM at hp
      have hp0 : 0 < (probNumerator r s : ℚ) :=
        (div_pos_iff_of_pos_right (by norm_num : (0 : ℚ) < 189378)).mp hp
      exact_mod_cast hp0
    have hh : s ∈ (fullRow r).powerset.filter (fun s => 0 < probNumerator r s ∧ localRank r s ≠ s.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hp', h⟩
    rw [(localLaw_weights r).2] at hh
    exact Finset.not_mem_empty s hh
  · intro e he
    have hh := localLaw_counts r
    have h : ¬ ((∑ s ∈ (fullRow r).powerset.filter (fun s => e ∈ s), probNumerator r s) ≠ 300 * demand e.val ∨
      (∑ s ∈ (fullRow r).powerset.filter (fun s => inClosure r s e), probNumerator r s) ≠
        1890 * localPressure ⟨r.val % 129, Nat.mod_lt _ (by decide)⟩ e.val) := by
      intro h'
      have hm : e ∈ ((fullRow r).filter fun f =>
        (∑ s ∈ (fullRow r).powerset.filter (fun s => f ∈ s), probNumerator r s) ≠ 300 * demand f.val ∨
        (∑ s ∈ (fullRow r).powerset.filter (fun s => inClosure r s f), probNumerator r s) ≠
          1890 * localPressure ⟨r.val % 129, Nat.mod_lt _ (by decide)⟩ f.val) :=
        Finset.mem_filter.mpr ⟨he, h'⟩
      rw [hh] at hm
      exact Finset.not_mem_empty e hm
    have h1 := not_ne_iff.mp (fun hyp => h (Or.inl hyp))
    have h2 := not_ne_iff.mp (fun hyp => h (Or.inr hyp))
    constructor
    · simp only [localPM, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, h1, x, Nat.cast_mul]
      ring
    · simp only [localPM, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, h2, Nat.cast_mul]
      ring

#print axioms local_law
end MatroidPressure
