import Suite.PPTV24QuantSourceIndices
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

def quantGrowthTestSize : ℕ→ℕ
  | 0=>3
  | j+1=>12288*(quantGrowthTestSize j)^2

def quantGrowthMultiplicity (m j : ℕ) : ℕ :=
  ∏ i∈Finset.Ico j m,(1+128*quantGrowthTestSize i)

def quantGrowthInitialBob (m : ℕ) : ℕ := 2*quantGrowthMultiplicity m 0+3

abbrev quantGrowthBase : ℕ := 129*65536

theorem quant_growth_test_size_pos (j : ℕ) : 0<quantGrowthTestSize j := by
  induction j with
  | zero=>decide
  | succ j ih=>simp only [quantGrowthTestSize]; positivity

theorem quant_growth_test_renormalized_bound (j : ℕ) :
    12288*quantGrowthTestSize j≤65536^(2^j:ℕ) := by
  induction j with
  | zero=>norm_num [quantGrowthTestSize]
  | succ j ih=>
    rw [quantGrowthTestSize,show (2:ℕ)^(j+1)=2^j*2 from pow_succ 2 j,pow_mul]
    calc
      _=(12288*quantGrowthTestSize j)^2 := by ring
      _≤_ := Nat.pow_le_pow_left ih 2

theorem quant_growth_test_size_bound (j : ℕ) : quantGrowthTestSize j≤quantGrowthBase^(2^j:ℕ) := by
  have H := quant_growth_test_renormalized_bound j
  exact (show quantGrowthTestSize j≤12288*quantGrowthTestSize j by omega).trans
    (H.trans (Nat.pow_le_pow_left (by decide) _))

theorem quant_growth_factor_bound (j : ℕ) :
    1+128*quantGrowthTestSize j≤quantGrowthBase^(2^j:ℕ) := by
  have S := quant_growth_test_renormalized_bound j
  have s1 := quant_growth_test_size_pos j
  have jj : 1≤(2:ℕ)^j := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _≤129*(12288*quantGrowthTestSize j) := by omega
    _≤129*(65536^(2^j:ℕ)) := Nat.mul_le_mul_left _ S
    _≤(129:ℕ)^(2^j:ℕ)*65536^(2^j:ℕ) :=
      Nat.mul_le_mul_right _ (by simpa only [pow_one] using
        (pow_le_pow_right' (by decide : 1≤(129:ℕ)) jj))
    _=quantGrowthBase^(2^j:ℕ) := (mul_pow _ _ _).symm

theorem quant_growth_multiplicity_terminal (m : ℕ) : quantGrowthMultiplicity m m=1 := by
  simp [quantGrowthMultiplicity]

theorem quant_growth_multiplicity_step (m j : ℕ) (h : j<m) :
    quantGrowthMultiplicity m j=(1+128*quantGrowthTestSize j)*quantGrowthMultiplicity m (j+1) := by
  have S : Finset.Ico j m=insert j (Finset.Ico (j+1) m) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  unfold quantGrowthMultiplicity
  rw [S,Finset.prod_insert (by simp)]

theorem quant_growth_pow_sum (m : ℕ) : (∑ i∈Finset.range m,(2:ℕ)^i)+1=2^m := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Finset.sum_range_succ,pow_succ]
    omega

theorem quant_growth_multiplicity_initial_bound (m : ℕ) :
    quantGrowthMultiplicity m 0≤quantGrowthBase^(∑ j∈Finset.range m,(2:ℕ)^j) := by
  unfold quantGrowthMultiplicity
  rw [Nat.Ico_zero_eq_range,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _=>quant_growth_factor_bound i)

theorem quant_growth_bob_bound (m : ℕ) : quantGrowthInitialBob m≤quantGrowthBase^(2^m:ℕ) := by
  have H := quant_growth_multiplicity_initial_bound m
  have P : 0<quantGrowthMultiplicity m 0 := by
    unfold quantGrowthMultiplicity
    exact Finset.prod_pos (fun i _=>by positivity)
  calc
    quantGrowthInitialBob m≤quantGrowthBase*quantGrowthMultiplicity m 0 := by
      change 2*quantGrowthMultiplicity m 0+3≤8454144*quantGrowthMultiplicity m 0
      omega
    _≤quantGrowthBase*quantGrowthBase^(∑ j∈Finset.range m,(2:ℕ)^j) := Nat.mul_le_mul_left _ H
    _=quantGrowthBase^(2^m:ℕ) := by rw [←pow_succ',quant_growth_pow_sum]

#print axioms quant_growth_multiplicity_step
#print axioms quant_growth_bob_bound
end
end LeanSuite.PPTSlot
