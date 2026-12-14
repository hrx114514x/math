import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

/-- Fixed 128 slots: tests are assignments, NOT arbitrary subsets of
the huge second-party space. Thus the witnessed list growth multiplies
the logarithm by 128 exactly. -/
theorem constantSlot_test_assignment_count (P : Type) [Fintype P] :
    Fintype.card (Fin 128→P)=(Fintype.card P)^128 := by simp

theorem constantSlot_tensor_party_count (A : Type) [Fintype A] :
    Fintype.card (Fin 128→A)=(Fintype.card A)^128 := by simp

theorem newTestLabel_count (P : Type) [Fintype P] (s : ℕ)
    (L : (Fin 128→P)→Type) [∀ q,Fintype (L q)]
    (h : ∀ q,Fintype.card (L q)≤12288*s^2) :
    Fintype.card (Σ q,L q)≤(Fintype.card P)^128*(12288*s^2) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : (Fin 128→P),12288*s^2 := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [constantSlot_test_assignment_count]

theorem directed_dimension_bound (m d : ℕ) (H : Fin (m+1)→Type)
    [∀ i,Fintype (H i)] (h : ∀ i,Fintype.card (H i)≤d) :
    Fintype.card (Σ i,H i)≤(m+1)*d := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (m+1),d := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

def quantitativeS : ℕ→ℕ
  | 0 => 3
  | n+1 => 12288*(quantitativeS n)^2

theorem quantitativeS_pos (n : ℕ) : 0<quantitativeS n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [quantitativeS]; positivity

theorem quantitativeS_explicit (n : ℕ) :
    quantitativeS n ≤ 2^(16*2^n-14) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have c : (12288:ℕ)≤2^14 := by decide
    have bm := Nat.mul_le_mul c (Nat.pow_le_pow_left ih 2)
    simp only [quantitativeS]
    apply bm.trans
    rw [← pow_mul,← pow_add]
    have hpos : 0<(2:ℕ)^n := by positivity
    rw [pow_succ]
    have eq : 14+(16*2^n-14)*2=16*(2^n*2)-14 := by omega
    rw [eq]

/-- The source's backward multiplicity cost, with q=1 at the last
stage. The product counts every chosen projection slice. -/
def quantitativeQ (m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range m, (1+128*quantitativeS j)

theorem quantitativeQ_explicit (m : ℕ) :
    quantitativeQ m≤2^(16*2^m) := by
  have per (j : ℕ) : 1+128*quantitativeS j≤2^(16*2^j) := by
    have S := quantitativeS_explicit j
    have n : 0<(2:ℕ)^j := by positivity
    calc
      _ ≤ 256*quantitativeS j := by have z := quantitativeS_pos j; omega
      _ ≤ 2^8 * 2^(16*2^j-14) := Nat.mul_le_mul_left _ S
      _ = 2^(8+(16*2^j-14)) := (pow_add 2 _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  unfold quantitativeQ
  have Z (m : ℕ) : (∑ j∈Finset.range m,(2:ℕ)^j)+1=2^m := by
    induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega
  calc
    _ ≤ ∏ j∈Finset.range m,(2:ℕ)^(16*2^j) := Finset.prod_le_prod' (fun j _ => per j)
    _ = 2^(16*(∑ j∈Finset.range m,2^j)) := by rw [Finset.prod_pow_eq_pow_sum,Finset.mul_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have z:=Z m; omega)

#print axioms quantitativeS_explicit
#print axioms quantitativeQ_explicit
end
end LeanSuite.PPTSlot
