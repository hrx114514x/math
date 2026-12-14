import Suite.PrattV40QuantitativeMarkedEnergy
import Suite.PrattV40QuantitativeResiduePhaseBridge

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

def natResidueHit (p x c : ℕ) : ℝ := if c ≡ x [MOD p] then 1 else 0

theorem centeredAtom_nat_real (p : ℕ) [NeZero p] (x c : ℕ) :
    centeredAtom p (c:ZMod p) (x:ZMod p) = ((natResidueHit p x c - 1/(p:ℝ):ℝ):ℂ) := by
  have he : (x:ZMod p) = (c:ZMod p) ↔ c ≡ x [MOD p] := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  unfold centeredAtom natResidueHit
  push_cast
  by_cases h : c ≡ x [MOD p]
  · simp only [if_pos h,if_pos (he.mpr h),Complex.ofReal_one,one_div]
  · simp only [if_neg h,if_neg (fun e => h (he.mp e)),Complex.ofReal_zero,one_div]

/-- The source's real first-moment error is precisely the complex
centered residual used to bound the actual marked sets. -/
theorem centered_nat_real_single_identity {Ω : Type*} (W : Finset Ω) (p : ℕ) [NeZero p]
    (ρ : Ω → ℝ) (c : Ω → ℕ) (x : ℕ) :
    weightedCenteredSingle W p (fun t => (ρ t:ℂ)) (fun t => (c t:ZMod p)) (x:ZMod p) =
      ((∑ t ∈ W, ρ t*natResidueHit p x (c t)) -
        (∑ t ∈ W, ρ t)*(1/(p:ℝ)):ℝ) := by
  unfold weightedCenteredSingle
  simp_rw [centeredAtom_nat_real]
  push_cast
  simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

/-- The source's centered pair test is exactly the real pair moment
minus both real marginals, with the light mass correction. -/
theorem centered_nat_real_pair_identity {Ω : Type*} (W : Finset Ω) (p q : ℕ)
    [NeZero p] [NeZero q] (ρ : Ω → ℝ) (c d : Ω → ℕ) (x y : ℕ) :
    weightedCenteredCross W p q (fun t => (ρ t:ℂ))
      (fun t => (c t:ZMod p)) (fun t => (d t:ZMod q)) (x:ZMod p) (y:ZMod q) =
      ((∑ t ∈ W, ρ t*natResidueHit p x (c t)*natResidueHit q y (d t)) -
        (1/(q:ℝ))*(∑ t ∈ W, ρ t*natResidueHit p x (c t)) -
        (1/(p:ℝ))*(∑ t ∈ W, ρ t*natResidueHit q y (d t)) +
        (∑ t ∈ W, ρ t)*(1/(p:ℝ))*(1/(q:ℝ)):ℝ) := by
  unfold weightedCenteredCross
  simp_rw [centeredAtom_nat_real]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

#print axioms centeredAtom_nat_real
#print axioms centered_nat_real_single_identity
#print axioms centered_nat_real_pair_identity
end
end QuantitativePratt
