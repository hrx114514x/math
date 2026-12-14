import Suite.PrattResumeAffineScales
import Suite.PrattV14EulerPrimeProduct

namespace Pratt
open scoped BigOperators
noncomputable section

/-- The actual prescribed residue modulus P₀ (all primes at most √ℓ)
    is small enough for endpoint absorption, by an elementary product bound. -/
def pratt_base_modulus (L : ℝ) : ℕ := ∏ p ∈ cutoffPrimes ⌊Real.sqrt L⌋₊,p

theorem pratt_base_modulus_pos (L : ℝ) : 0<pratt_base_modulus L := by
  unfold pratt_base_modulus
  exact Finset.prod_pos (fun p hp=>(Finset.mem_filter.mp hp).2.pos)

theorem pratt_base_modulus_log (L : ℝ) (hL : 65536≤L) :
    Real.log (pratt_base_modulus L:ℝ)≤L/8 := by
  let X := Real.sqrt L
  let Y := ⌊X⌋₊
  let S := cutoffPrimes Y
  have hL0 : 0≤L := by linarith
  have hX2 : X^2=L := Real.sq_sqrt hL0
  have hX0 : 0≤X := Real.sqrt_nonneg L
  have hX : 256≤X := by nlinarith
  have hXp : 0<X := by linarith
  have hX1 : 1≤X := by linarith
  have hY : (Y:ℝ)≤X := Nat.floor_le hX0
  have hLogX : Real.log X≤X/8 := by
    let V := Real.sqrt X
    have v0 : 0≤V := Real.sqrt_nonneg X
    have v2 : V^2=X := Real.sq_sqrt hX0
    have v : 16≤V := by nlinarith
    have Hv := Real.log_le_sub_one_of_pos (show 0<V by linarith)
    have Hx : Real.log X=2*Real.log V := by
      rw [← v2,Real.log_pow]
      norm_num
    have HC := mul_le_mul_of_nonneg_right v v0
    rw [Hx]
    nlinarith [HC]
  have hS (p : ℕ) (hp : p∈S) : p.Prime ∧ p≤Y :=
    ⟨(Finset.mem_filter.mp hp).2,Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)⟩
  have hScard : S.card≤Y := by
    have H : S⊆Finset.Icc 1 Y := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hS p hp).1.one_lt.le,(hS p hp).2⟩
    have H' := Finset.card_le_card H
    rw [Nat.card_Icc] at H'
    simpa using H'
  change Real.log ((∏ p ∈ S,p:ℕ):ℝ)≤_
  rw [Nat.cast_prod,Real.log_prod _ _ (fun p hp=>by exact_mod_cast (hS p hp).1.ne_zero)]
  calc
    _ ≤ ∑ p ∈ S, Real.log X := Finset.sum_le_sum (fun p hp =>
      Real.log_le_log (by exact_mod_cast (hS p hp).1.pos)
        ((show (p:ℝ)≤Y by exact_mod_cast (hS p hp).2).trans hY))
    _ = (S.card:ℝ)*Real.log X := by simp
    _ ≤ X*Real.log X :=
      mul_le_mul_of_nonneg_right ((show (S.card:ℝ)≤Y by exact_mod_cast hScard).trans hY)
        (Real.log_nonneg hX1)
    _ ≤ X*(X/8) := mul_le_mul_of_nonneg_left hLogX hX0
    _ = _ := by rw [show X*(X/8)=X^2/8 by ring,hX2]

#print axioms pratt_base_modulus_log
end
end Pratt
