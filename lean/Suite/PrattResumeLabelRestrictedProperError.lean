import Suite.PrattResumeLabelPrimeNormalization
import Suite.PrattResumeLabelDyadicGeneralReindex
import Suite.PrattResumeLabelProperPowerWeightedError
import Suite.PrattResumeLabelVonMangoldtFactorial

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelPrimeMangoldt (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n:ℝ) else 0

def prattLabelProperMangoldt (n : ℕ) : ℝ :=
  if IsPrimePow n ∧ ¬n.Prime then prattLabelVonMangoldt n else 0

theorem pratt_label_prime_mangoldt_split (n : ℕ) :
    prattLabelVonMangoldt n-prattLabelPrimeMangoldt n=prattLabelProperMangoldt n := by
  unfold prattLabelPrimeMangoldt prattLabelProperMangoldt
  by_cases h : n.Prime
  · rw [if_pos h,if_neg (fun H=>H.2 h),pratt_label_von_mangoldt_exact,
      ArithmeticFunction.vonMangoldt_apply_prime h,sub_self]
  · rw [if_neg h,sub_zero]
    by_cases hp : IsPrimePow n
    · exact (if_pos ⟨hp,h⟩).symm
    · rw [if_neg (fun H=>hp H.1),prattLabelVonMangoldt,if_neg hp]

theorem pratt_label_proper_mangoldt_nonneg (n : ℕ) : 0≤prattLabelProperMangoldt n := by
  unfold prattLabelProperMangoldt
  split
  · rw [pratt_label_von_mangoldt_exact]
    exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

/-- The higher-power error also has arbitrary saving when the retained
cofactor predicate varies with d and m. No cancellation is used. -/
theorem pratt_label_dyadic_restricted_proper_error (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
    ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) → ∀ T : ℕ→ℕ→Prop,
      |∑ d∈Finset.Icc 1 (2*X),∑ m∈(Finset.Icc 1 (2*X)).filter (fun m=>X<d*m+1 ∧ d*m+1≤2*X),
        if T d m then W d*prattLabelProperMangoldt (d*m+1) else 0|≤K*(X:ℝ)*U^(-A) := by
  obtain ⟨K,hK,H⟩ := pratt_label_proper_power_weighted_error A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [H] with X HX
  dsimp only
  intro W hW T
  let S := (prattLabelDyadicShiftSupport X).filter (fun h=>IsPrimePow (h+1) ∧ ¬(h+1).Prime)
  let V (d : ℕ) := |W d|
  have hSV : S⊆prattLabelProperPowersShift (2*X) := by
    intro h hh
    obtain ⟨H,hPow,hNp⟩:=Finset.mem_filter.mp hh
    obtain ⟨hI,hD⟩:=Finset.mem_filter.mp H
    exact Finset.mem_filter.mpr ⟨hI,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _,hD.2⟩,hPow,hNp⟩⟩
  have HE : prattLabelDyadicAffineSum X V prattLabelProperMangoldt =
        ∑ h∈S,(∑ d∈h.divisors,V d)*prattLabelVonMangoldt (h+1) := by
    rw [pratt_label_dyadic_affine_sum_divisors]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h hh
    unfold prattLabelProperMangoldt
    split <;> simp
  have HN : prattLabelDyadicAffineSum X V prattLabelProperMangoldt≤K*(X:ℝ)*(Real.log (X:ℝ))^(-A) := by
    rw [HE]
    exact (le_abs_self _).trans (HX V (fun d=>by simpa only [V,abs_abs] using hW d) S hSV)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans HN
  unfold prattLabelDyadicAffineSum
  apply Finset.sum_le_sum
  intro d hd
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  split
  · rw [abs_mul,abs_of_nonneg (pratt_label_proper_mangoldt_nonneg _)]
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) (pratt_label_proper_mangoldt_nonneg _)

/-- Ordinary affine sum of the true prime log weight is the same quantity
as the original dyadic prime sum. -/
theorem pratt_label_prime_mangoldt_affine (X : ℕ) (W : ℕ→ℝ) :
    prattLabelDyadicAffineSum X W prattLabelPrimeMangoldt=prattLabelDyadicPrimeLogSum X W := by
  rw [pratt_label_dyadic_affine_sum_divisors]
  unfold prattLabelDyadicPrimeLogSum prattLabelPrimeShiftSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  unfold prattLabelPrimeMangoldt
  split <;> simp

#print axioms pratt_label_dyadic_restricted_proper_error
#print axioms pratt_label_prime_mangoldt_affine
end
end Pratt
