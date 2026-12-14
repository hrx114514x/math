import Suite.FranklV22YZLateTwoRootRaw

namespace FranklV22YZLateTwoRootRaw
open Real Set Finset
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyRawTransfer (bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)

theorem raw_size_bias_moments {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w q : C→I→ℝ) (m : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j, ∑ i,w j i=1)
    (hm : ∑ j,v j*(∑ i,w j i*q j i)=m) (m0 : 0<m) :
    (∑ j,v j*(∑ i,w j i*(q j i/m)))=1 ∧
    (∑ j,v j*(∑ i,w j i*(q j i/m)*A0 (q j i)))=
      (∑ j,v j*(∑ i,w j i*bitEntropy (q j i)))/m ∧
    m*(∑ j,v j*(∑ i,w j i*(q j i/m)*(q j i)⁻¹))≤1 := by
  refine ⟨?_,?_,?_⟩
  · simp only [←mul_div_assoc,←Finset.sum_div,hm,div_self m0.ne']
  · have H (j : C) (i : I) : w j i*(q j i/m)*A0 (q j i)=w j i*bitEntropy (q j i)/m := by
      by_cases Z : q j i=0
      · simp [Z,bitEntropy_eq_bin]
      · unfold A0
        field_simp [Z,m0.ne']
        ring
    calc
      _ = ∑ j,v j*(∑ i,w j i*bitEntropy (q j i)/m) := by simp only [H]
      _ = _ := by simp only [←Finset.sum_div,←mul_div_assoc]
  · have H (j : C) (i : I) : m*(w j i*(q j i/m)*(q j i)⁻¹)≤w j i := by
      by_cases Z : q j i=0
      · simp [Z,hw0 j i]
      · apply le_of_eq
        field_simp [Z,m0.ne']
        ring
    rw [Finset.mul_sum,←hv]
    refine Finset.sum_le_sum fun j _=>?_
    rw [mul_left_comm,Finset.mul_sum]
    calc
      _ ≤ v j*(∑ i,w j i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>H j i)) (hv0 j)
      _ = _ := by simp only [hw,mul_one]

end FranklV22YZLateTwoRootRaw
#print axioms FranklV22YZLateTwoRootRaw.raw_size_bias_moments
