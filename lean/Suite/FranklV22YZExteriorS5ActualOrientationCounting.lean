import Suite.FranklV22YZExteriorS5ActualLowArityPower

namespace FranklV22YZExteriorS5ActualLowArityPower
open Finset Set
open scoped BigOperators
open Classical

theorem orientation_integrand_power_lower {s g : ℝ} (S : s∈Icc (0:ℝ) 1)
    (G : 0≤g) (SG : 2*g≤s) {j d : ℕ} (DJ : d<j) :
    let v := 1-s+2*g
    2^(j-d)*g^j/v^(j-d) ≤ s^(j-d)*g^d := by
  dsimp only
  let v := 1-s+2*g
  change 2^(j-d)*g^j/v^(j-d) ≤ s^(j-d)*g^d
  have K := original_orientation_scalar_fill S G SG
  have V0 : 0≤v := K.1.1
  by_cases Z : v=0
  · have T : (j-d)≠0 := Nat.ne_of_gt (Nat.sub_pos_of_lt DJ)
    simp [Z,T,mul_nonneg (pow_nonneg S.1 _) (pow_nonneg G _)]
  · have V : 0<v := lt_of_le_of_ne V0 (Ne.symm Z)
    have SV : (2*g)/v≤s := (div_le_iff₀ V).2 K.2.1
    have H := pow_le_pow_left₀ (div_nonneg (by positivity) V.le) SV (j-d)
    have ZJ : (j-d)+d=j := Nat.sub_add_cancel DJ.le
    calc
      _ = ((2*g)/v)^(j-d)*g^d := by
        rw [div_pow,mul_pow,div_mul_eq_mul_div,mul_assoc,←pow_add,ZJ]
      _ ≤ _ := mul_le_mul_of_nonneg_right H (pow_nonneg G _)

def differingSites {n : ℕ} (σ τ : Fin n→Bool) : Finset (Fin n) :=
  univ.filter fun i=>σ i≠τ i

def orderedOrientationPairs {n : ℕ} (b : Fin n) (d : ℕ) :
    Finset ((Fin n→Bool)×(Fin n→Bool)) :=
  univ.filter fun z=>z.1 b=z.2 b ∧ (differingSites z.1 z.2).card=d

/-- For a distinguished fixed side in two returns, every distance-one
unordered choice occurs twice in the ordered count. -/
theorem original_S5_two_ordered_count (b : Fin 2) :
    (orderedOrientationPairs b 1).card=4 := by
  fin_cases b <;> native_decide

/-- Original S5 three-return dispersion counts, without identifying
any two different actual orientations via probability symmetry. -/
theorem original_S5_three_ordered_counts (b : Fin 3) :
    (orderedOrientationPairs b 1).card=16 ∧ (orderedOrientationPairs b 2).card=8 := by
  fin_cases b <;> native_decide

theorem original_S5_two_half_ordered (b : Fin 2) :
    ((orderedOrientationPairs b 1).card:ℚ)/2=2 := by
  rw [original_S5_two_ordered_count]
  norm_num

theorem original_S5_three_half_ordered (b : Fin 3) :
    ((orderedOrientationPairs b 1).card:ℚ)/2=8 ∧ ((orderedOrientationPairs b 2).card:ℚ)/2=4 := by
  obtain ⟨A,B⟩ := original_S5_three_ordered_counts b
  rw [A,B]
  norm_num

end FranklV22YZExteriorS5ActualLowArityPower
#print axioms FranklV22YZExteriorS5ActualLowArityPower.orientation_integrand_power_lower
#print axioms FranklV22YZExteriorS5ActualLowArityPower.original_S5_three_half_ordered
