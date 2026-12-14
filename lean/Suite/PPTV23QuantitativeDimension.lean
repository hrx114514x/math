import Suite.PPTV23QuantitativeCounts

namespace LeanSuite.PPTSlot
open scoped BigOperators

/-- Explicit final dimension ledger conditional only on initial and
one-step cardinality bounds. This isolates arithmetic from the
growing-seed and constant-slot geometric construction. -/
theorem constant_slot_dimension_ledger (m : ℕ) (P d : ℕ→ℕ)
    (hP0 : P 0≤(2*quantitativeQ m+3)^6)
    (hd0 : d 0≤2*quantitativeQ m+3)
    (hP : ∀ j,P (j+1)≤(P j)^128)
    (hd : ∀ j,d (j+1)≤max ((d j)^128) (P (j+1)*quantitativeS (j+1))) :
    (m+2)*d m ≤ 2^(132*256^m+m+2) := by
  let U := 16*2^m+3
  have base : 2*quantitativeQ m+3 ≤ 2^U := by
    have q := quantitativeQ_explicit m
    have o : 0<(2:ℕ)^(16*2^m) := by positivity
    dsimp [U]
    rw [pow_add]
    omega
  have p (j : ℕ) : P j≤2^((6*U)*128^j) := by
    induction j with
    | zero =>
      simpa only [pow_zero,mul_one,pow_mul,mul_comm 6 U] using
        hP0.trans (Nat.pow_le_pow_left base 6)
    | succ j ih =>
      calc
        _ ≤ (P j)^128 := hP j
        _ ≤ (2^((6*U)*128^j))^128 := Nat.pow_le_pow_left ih _
        _ = _ := by rw [← pow_mul,pow_succ,mul_assoc]
  have s (j : ℕ) : quantitativeS j≤2^(16*128^j) := by
    apply (quantitativeS_explicit j).trans
    apply Nat.pow_le_pow_right (by decide)
    have z : (2:ℕ)^j ≤ 128^j := Nat.pow_le_pow_left (by decide) _
    omega
  let C := 6*U+16
  have d1 (j : ℕ) : d j≤2^(C*128^j) := by
    induction j with
    | zero =>
      apply hd0.trans (base.trans _)
      apply Nat.pow_le_pow_right (by decide)
      simp [C]
      omega
    | succ j ih =>
      apply (hd j).trans (max_le _ _)
      · calc
          _ ≤ (2^(C*128^j))^128 := Nat.pow_le_pow_left ih _
          _ = _ := by rw [← pow_mul,pow_succ,mul_assoc]
      · calc
          _ ≤ 2^(6*U*128^(j+1))*2^(16*128^(j+1)) := Nat.mul_le_mul (p (j+1)) (s (j+1))
          _ = _ := by rw [← pow_add]; congr 1; dsimp [C]; ring
  have cM : C*128^m ≤ 132*256^m := by
    have e : (256:ℕ)^m=(2:ℕ)^m*128^m := by rw [← mul_pow]; rfl
    rw [e,← mul_assoc]
    apply Nat.mul_le_mul_right
    have z : 0<(2:ℕ)^m := by positivity
    dsimp [C,U]
    omega
  have mE : m+2≤(2:ℕ)^(m+2) := by
    have aux (j : ℕ) : j≤(2:ℕ)^j := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ]
        have pp : 0<(2:ℕ)^j := by positivity
        omega
    exact aux _
  calc
    _ ≤ 2^(m+2)*2^(132*256^m) :=
      Nat.mul_le_mul mE ((d1 m).trans (Nat.pow_le_pow_right (by decide) cM))
    _ = _ := by rw [← pow_add]; congr 1; omega

#print axioms constant_slot_dimension_ledger
end LeanSuite.PPTSlot
