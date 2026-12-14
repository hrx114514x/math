import Suite.PPTV24QuantSourceGrowthSizes
import Mathlib.Data.Fintype.Card

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

theorem quant_growth_test_count_bound (m : ℕ) (P : ℕ→ℕ)
    (start : P 0≤(quantGrowthInitialBob m)^6)
    (step : ∀ j, P (j+1)≤(P j)^128) (j : ℕ) :
    P j≤quantGrowthBase^((6*2^m)*128^j : ℕ) := by
  induction j with
  | zero=>
    calc
      _≤(quantGrowthInitialBob m)^6 := start
      _≤(quantGrowthBase^(2^m:ℕ))^6 := Nat.pow_le_pow_left (quant_growth_bob_bound m) _
      _=_ := by rw [←pow_mul,pow_zero,mul_one,mul_comm 6]
  | succ j ih=>
    calc
      _≤(P j)^128 := step j
      _≤(quantGrowthBase^((6*2^m)*128^j:ℕ))^128 := Nat.pow_le_pow_left ih _
      _=_ := by rw [←pow_mul,pow_succ,mul_assoc]

/-- The author's literal stage dimensions, before adding direct-sum
clock flags. No enumeration of Bob basis completions is assumed. -/
theorem quant_growth_stage_dimension_bound (m : ℕ) (P d : ℕ→ℕ)
    (P0 : P 0≤(quantGrowthInitialBob m)^6)
    (Ps : ∀ j, P (j+1)≤(P j)^128)
    (d0 : d 0≤quantGrowthInitialBob m)
    (ds : ∀ j, d (j+1)≤(d j)^128*(P (j+1)*quantGrowthTestSize (j+1))) :
    ∀ j≤m, d j≤quantGrowthBase^((1+7*j)*2^m*128^j:ℕ) := by
  intro j
  induction j with
  | zero=>
    intro _
    simpa using d0.trans (quant_growth_bob_bound m)
  | succ j ih=>
    intro hj
    have L := ih (by omega)
    have K := quant_growth_test_count_bound m P P0 Ps (j+1)
    have S := (quant_growth_test_size_bound (j+1)).trans
      (pow_le_pow_right' (by decide : 1≤quantGrowthBase)
        (pow_le_pow_right' (by decide : 1≤(2:ℕ)) hj))
    have s' : quantGrowthTestSize (j+1)≤quantGrowthBase^(2^m*128^(j+1):ℕ) := by
      exact S.trans (pow_le_pow_right' (by decide : 1≤quantGrowthBase) (by
        simpa only [mul_one] using Nat.mul_le_mul_left (2^m)
          (Nat.one_le_iff_ne_zero.mpr (by positivity : (128:ℕ)^(j+1)≠0))))
    calc
      _≤(d j)^128*(P (j+1)*quantGrowthTestSize (j+1)) := ds j
      _≤(quantGrowthBase^((1+7*j)*2^m*128^j:ℕ))^128*
          (quantGrowthBase^((6*2^m)*128^(j+1):ℕ)*quantGrowthBase^(2^m*128^(j+1):ℕ)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left L _) (Nat.mul_le_mul K s')
      _=_ := by
        rw [←pow_mul,←pow_add,←pow_add,pow_succ (128:ℕ) j]
        congr 1
        ring

theorem quant_growth_nat_le_pow_two (n : ℕ) : n≤2^n := by
  induction n with
  | zero=>decide
  | succ n hn=>
    rw [pow_succ]
    have p : 0<(2:ℕ)^n := by positivity
    omega

/-- The direct sum of at most m+2 true stage spaces fits the
double-exponential budget with an explicit constant and clock cost. -/
theorem quant_growth_directed_card_budget (m : ℕ) (H : Fin (m+2)→Type)
    [∀ i,Fintype (H i)]
    (hCard : ∀ i, Fintype.card (H i)≤quantGrowthBase^((1+7*m)*256^m:ℕ)) :
    Fintype.card (Σ i,H i)≤2^(2^(9*m+11):ℕ) := by
  rw [Fintype.card_sigma]
  have Up : (∑ i : Fin (m+2),Fintype.card (H i))≤
      (m+2)*quantGrowthBase^((1+7*m)*256^m:ℕ) := by
    calc
      _≤∑ _i : Fin (m+2),quantGrowthBase^((1+7*m)*256^m:ℕ) :=
        Finset.sum_le_sum (fun i _=>hCard i)
      _=_ := by simp
  have c : m+2≤quantGrowthBase^(m+2) := (quant_growth_nat_le_pow_two _).trans
    (Nat.pow_le_pow_left (by decide) _)
  have D : (1+7*m)*256^m+(m+2)≤16*(m+2)*256^m := by
    have p : 1≤(256:ℕ)^m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have Q := Nat.mul_le_mul_left (m+2) p
    have R : (1+7*m)+(m+2)≤16*(m+2) := by omega
    simpa only [mul_one,add_mul] using (Nat.add_le_add_left Q ((1+7*m)*256^m)).trans
      (by simpa only [add_mul] using Nat.mul_le_mul_right (256^m) R)
  have E : 16*(m+2)*256^m≤(2:ℕ)^(9*m+6) := by
    calc
      _≤16*(2^(m+2):ℕ)*256^m := by gcongr; exact quant_growth_nat_le_pow_two _
      _=2^(9*m+6) := by
        rw [show (16:ℕ)=2^4 by norm_num,show (256:ℕ)=2^8 by norm_num,
          ←pow_mul,←pow_add,←pow_add]
        congr 1
        omega
  calc
    _≤(m+2)*quantGrowthBase^((1+7*m)*256^m:ℕ) := Up
    _≤quantGrowthBase^(m+2)*quantGrowthBase^((1+7*m)*256^m:ℕ) := Nat.mul_le_mul_right _ c
    _≤quantGrowthBase^((2:ℕ)^(9*m+6)) := by
      rw [←pow_add]
      exact pow_le_pow_right' (by decide : 1≤quantGrowthBase)
        (by simpa only [add_comm] using D.trans E)
    _≤(2^24:ℕ)^(2^(9*m+6):ℕ) := Nat.pow_le_pow_left (by decide) _
    _≤_ := by
      rw [←pow_mul]
      apply pow_le_pow_right' (by decide : 1≤(2:ℕ))
      change 24*(2:ℕ)^(9*m+6)≤(2:ℕ)^(9*m+11)
      calc
        _≤(2:ℕ)^(9*m+6)*2^5 := by
          rw [mul_comm 24]
          exact Nat.mul_le_mul_left ((2:ℕ)^(9*m+6)) (by decide)
        _=_ := by rw [←pow_add]

#print axioms quant_growth_stage_dimension_bound
#print axioms quant_growth_directed_card_budget
end
end LeanSuite.PPTSlot
