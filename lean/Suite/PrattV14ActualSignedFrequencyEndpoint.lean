import Suite.PrattV14SignedPrimitiveFrequency
import Suite.PrattV14ActualRelaxedMoment

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinatewise sign flip is an involution on all actual frequency
    tuples. The conjugated half is the only flipped half. -/
def actualFrequencySignFlip (r : ι→ℕ) (sign : ι→Bool) :
    ((i : ι)→ZMod (r i)) ≃ ((i : ι)→ZMod (r i)) where
  toFun a i := if sign i then -a i else a i
  invFun a i := if sign i then -a i else a i
  left_inv a := by funext i; cases h : sign i <;> simp [h]
  right_inv a := by funext i; cases h : sign i <;> simp [h]

theorem actualFrequencySignFlip_primitive (r : ι→ℕ) [∀ i,NeZero (r i)] (sign : ι→Bool)
    (a : (i : ι)→ZMod (r i)) :
    (∀ i,(actualFrequencySignFlip r sign a i).val.Coprime (r i)) ↔
      ∀ i,(a i).val.Coprime (r i) := by
  have H (i : ι) :
      (actualFrequencySignFlip r sign a i).val.Coprime (r i) ↔ (a i).val.Coprime (r i) := by
    cases h : sign i
    · simp [actualFrequencySignFlip,h]
    · simpa [actualFrequencySignFlip,h] using primitive_zmod_negation (r i) (a i)
  simp_rw [H]

theorem actualMomentFourier_flip (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (S : Finset ℕ) (sign : ι→Bool) (a : (i : ι)→ZMod (r i)) (i : ι) :
    actualMomentFourier D hD r hr S i (actualFrequencySignFlip r sign a i) =
      actualMomentFourier D hD r hr S i (a i) := by
  letI : NeZero (r i) := ⟨denom_ne_zero hD (hr i)⟩
  cases h : sign i
  · simp [actualFrequencySignFlip,h]
  · simpa [actualFrequencySignFlip,h,actualMomentFourier] using stdAddChar_fourier_norm_neg (r i) S (a i)

/-- Actual signed interval endpoint with exactly the NATURAL congruence
    used by the counted primitive-frequency main term. -/
theorem actual_signed_frequency_interval (D q N : ℕ) (hD : Squarefree D) [NeZero D]
    (r : ι→ℕ) (hr : ∀ i,r i∣D) [∀ i,NeZero (r i)] (sign : ι→Bool)
    (a : (i : ι)→ZMod (r i)) :
    let φ (i : ι) (j : ℕ) :=
      ZMod.stdAddChar (N:=r i) (a i *
        squarefreeNegInvPerm (r i) (hD.squarefree_of_dvd (hr i)) ((q+j:ℕ):ZMod (r i)))
    ‖(∑ j∈Finset.range N,∏ i,if sign i then conj (φ i j) else φ i j) -
      (if D∣∑ i,(actualFrequencySignFlip r sign a i).val*(D/r i) then (N:ℂ) else 0)‖ ≤ D := by
  dsimp only
  let b (i : ι) : ZMod (r i) := actualFrequencySignFlip r sign a i
  have HC : ((D:ℤ)∣∑ i,Int.ofNat (D/r i)*Int.ofNat (b i).val) ↔
      D∣∑ i,(b i).val*(D/r i) := by
    have HE : (∑ i,Int.ofNat (D/r i)*Int.ofNat (b i).val) = ((∑ i,(b i).val*(D/r i):ℕ):ℤ) := by
      simp only [Int.ofNat_eq_coe,Nat.cast_sum,Nat.cast_mul,mul_comm]
    rw [HE]
    exact Int.natCast_dvd_natCast
  have H := actual_frequency_interval_endpoint D q N hD r hr (fun i=>Int.ofNat (b i).val)
  have HI : (if (D:ℤ)∣∑ i,Int.ofNat (D/r i)*Int.ofNat (b i).val then (N:ℂ) else 0) =
      (if D∣∑ i,(b i).val*(D/r i) then (N:ℂ) else 0) := by
    by_cases Hb : D∣∑ i,(b i).val*(D/r i)
    · rw [if_pos (HC.mpr Hb),if_pos Hb]
    · have Hn : ¬(D:ℤ)∣∑ i,Int.ofNat (D/r i)*Int.ofNat (b i).val :=
        fun H=>Hb (HC.mp H)
      rw [if_neg Hn,if_neg Hb]
  rw [HI] at H
  simp only [Int.ofNat_eq_coe,Int.cast_natCast,ZMod.natCast_zmod_val] at H
  convert H using 3
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  cases h : sign i <;> simp [b,actualFrequencySignFlip,h,stdAddChar_conj_neg,neg_mul]

#print axioms actualFrequencySignFlip_primitive
#print axioms actual_signed_frequency_interval
end
end Pratt
