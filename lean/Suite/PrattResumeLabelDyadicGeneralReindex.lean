import Suite.PrattResumeLabelMarkedReindex

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelDyadicAffineSum (X : ℕ) (W F : ℕ→ℝ) : ℝ :=
  ∑ d∈Finset.Icc 1 (2*X),∑ m∈(Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X),
    W d*F (d*m+1)

def prattLabelDyadicShiftSupport (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2*X)).filter (fun h=>X<h+1 ∧ h+1≤2*X)

/-- Literal outer affine-sum to all divisors of n−1, without changing
the source dyad. -/
theorem pratt_label_dyadic_affine_sum_divisors (X : ℕ) (W F : ℕ→ℝ) :
    prattLabelDyadicAffineSum X W F =
    ∑ h∈prattLabelDyadicShiftSupport X,(∑ d∈h.divisors,W d)*F (h+1) := by
  classical
  let N := 2*X
  let I := Finset.Icc 1 N
  let G (h : ℕ) := if X<h+1 ∧ h+1≤2*X then F (h+1) else 0
  have H := pratt_marked_divisor_reindex N W (fun _=>1) G
  simp only [mul_one,prattMarkedCoefficient] at H
  unfold prattLabelDyadicAffineSum prattLabelDyadicShiftSupport
  change (∑ d∈I,∑ m∈I.filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X),_) = _
  rw [←show (∑ h∈I,(∑ d∈h.divisors,W d)*G h)=
    ∑ h∈I.filter (fun h=>X<h+1 ∧ h+1≤2*X),(∑ d∈h.divisors,W d)*F (h+1) by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro h hh
      unfold G
      split <;> simp]
  rw [←H,Finset.sum_filter,Finset.sum_product (f:=fun z : ℕ×ℕ=>
    if z.1*z.2≤N then W z.1*G (z.1*z.2) else 0)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  change (if X<d*m+1 ∧ d*m+1≤2*X then W d*F (d*m+1) else 0)=
    (if d*m≤N then W d*G (d*m) else 0)
  by_cases H : X<d*m+1 ∧ d*m+1≤2*X
  · rw [if_pos H,if_pos (show d*m≤N by unfold N; omega)]
    unfold G
    rw [if_pos H]
  · rw [if_neg H]
    unfold G
    rw [if_neg H,mul_zero]
    split <;> rfl

#print axioms pratt_label_dyadic_affine_sum_divisors
end
end Pratt
