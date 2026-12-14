import Suite.PrattResumeLabelPrimeNormalization
import Suite.PrattResumeLabelProperPowerWeightedError
import Suite.PrattResumeLabelVonMangoldtFactorial

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- Exact reindex and removal of genuine higher prime powers on the original
dyad, uniformly for every allowable signed divisor weight. -/
theorem pratt_label_dyadic_mangoldt_prime_log_error (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
    ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) →
      |prattLabelDyadicAffineSum X W prattLabelVonMangoldt-prattLabelDyadicPrimeLogSum X W|≤
        K*(X:ℝ)*U^(-A) := by
  obtain ⟨K,hK,H⟩:=pratt_label_proper_power_weighted_error A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [H] with X HX
  dsimp only
  intro W hW
  let I := prattLabelDyadicShiftSupport X
  let F (h : ℕ) := (∑ d∈h.divisors,W d)*prattLabelVonMangoldt (h+1)
  let S := (I.filter (fun h=>¬(h+1).Prime)).filter (fun h=>IsPrimePow (h+1))
  have HS : S⊆prattLabelProperPowersShift (2*X) := by
    intro h hh
    obtain ⟨H1,hPow⟩:=Finset.mem_filter.mp hh
    obtain ⟨H2,hNp⟩:=Finset.mem_filter.mp H1
    obtain ⟨hI,hD⟩:=Finset.mem_filter.mp H2
    exact Finset.mem_filter.mpr ⟨hI,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _,hD.2⟩,hPow,hNp⟩⟩
  have hGood :
      (∑ h∈I.filter (fun h=>(h+1).Prime),F h)=prattLabelDyadicPrimeLogSum X W := by
    unfold prattLabelDyadicPrimeLogSum prattLabelPrimeShiftSupport
    apply Finset.sum_congr rfl
    intro h hh
    have HP := (Finset.mem_filter.mp hh).2
    unfold F
    rw [pratt_label_von_mangoldt_exact,ArithmeticFunction.vonMangoldt_apply_prime HP]
  have hBad : (∑ h∈I.filter (fun h=>¬(h+1).Prime),F h)=∑ h∈S,F h := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro h hh hS
    have Hv : ¬IsPrimePow (h+1) := fun H=>hS (Finset.mem_filter.mpr ⟨hh,H⟩)
    unfold F prattLabelVonMangoldt
    rw [if_neg Hv,mul_zero]
  rw [pratt_label_dyadic_affine_sum_divisors X W prattLabelVonMangoldt]
  change |(∑ h∈I,F h)-prattLabelDyadicPrimeLogSum X W|≤_
  rw [←Finset.sum_filter_add_sum_filter_not I (fun h=>(h+1).Prime) F,hGood,hBad,add_sub_cancel_left]
  exact HX W hW S HS

/-- The support reindex itself recovers the manuscript's literal prime sum
over p−1 divisors, not just an isomorphic abstract statistic. -/
theorem pratt_label_dyadic_prime_plain_original (X : ℕ) (hX : 0<X) (W : ℕ→ℝ) :
    prattLabelDyadicPrimePlainSum X W=
      ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,∑ d∈(p-1).divisors,W d := by
  let S := prattLabelPrimeShiftSupport X
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  have E : S.image (fun h=>h+1)=P := by
    ext p
    constructor
    · intro hp
      obtain ⟨h,hh,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨H,hP⟩:=Finset.mem_filter.mp hh
      obtain ⟨Hi,Hd⟩:=Finset.mem_filter.mp H
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,Hd.2⟩,hP⟩
    · intro hp
      obtain ⟨H,hP⟩:=Finset.mem_filter.mp hp
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp H
      have HE : p-1+1=p := by omega
      refine Finset.mem_image.mpr ⟨p-1,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by rw [HE]; omega⟩,
          by rw [HE]; exact hP⟩,HE⟩
  change (∑ h∈S,∑ d∈h.divisors,W d)=∑ p∈P,∑ d∈(p-1).divisors,W d
  rw [←E,Finset.sum_image]
  · simp
  · intro a ha b hb H
    exact Nat.add_right_cancel H

#print axioms pratt_label_dyadic_mangoldt_prime_log_error
#print axioms pratt_label_dyadic_prime_plain_original
end
end Pratt
