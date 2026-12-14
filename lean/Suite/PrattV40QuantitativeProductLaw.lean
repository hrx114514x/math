import Suite.PrattV40QuantitativeExponentMean
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section

def exponentMass (p : ℝ) (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((p-1)*(p⁻¹)^(j+1))

theorem exponentMass_tsum (p : ℝ) (hp : 1 < p) : ∑' j, exponentMass p j = 1 := by
  have hs := smooth_prime_exponent_normalized p hp
  have h0 : 0 < p := by linarith
  unfold exponentMass
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (sub_nonneg.mpr hp.le) (pow_nonneg (inv_nonneg.mpr h0.le) (n+1))) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_one]

/-- The genuine product law of the source on the finitely many dividing
prime exponents. It has total probability one even though the exponent
space at each coordinate is countably infinite. -/
theorem finite_independent_exponent_mass (n : ℕ) (p : Fin n → ℝ)
    (hp : ∀ i, 1 < p i) :
    (∑' k : Fin n → ℕ, ∏ i : Fin n, exponentMass (p i) (k i)) = 1 := by
  induction n with
  | zero =>
    haveI : Unique (Fin 0 → ℕ) := ⟨⟨fun i => Fin.elim0 i⟩,
      fun f => funext (fun i => Fin.elim0 i)⟩
    simp
  | succ n ih =>
    let E : (Fin (n+1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun z => Fin.cons z.1 z.2
        left_inv := fun f => by funext i; exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun z => by cases z; simp }
    rw [← E.symm.tsum_eq (fun k => ∏ i : Fin (n+1), exponentMass (p i) (k i))]
    have he (z : ℕ × (Fin n → ℕ)) :
        (∏ i : Fin (n+1), exponentMass (p i) ((E.symm z) i)) =
          exponentMass (p 0) z.1 * ∏ i : Fin n, exponentMass (p i.succ) (z.2 i) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [he]
    rw [ENNReal.tsum_prod' (f := fun z : ℕ × (Fin n → ℕ) =>
      exponentMass (p 0) z.1 * ∏ i : Fin n, exponentMass (p i.succ) (z.2 i))]
    simp only [ENNReal.tsum_mul_left, ih (fun i => p i.succ) (fun i => hp i.succ), mul_one]
    exact exponentMass_tsum _ (hp 0)

/-- Source weight of an eligible predecessor after the independent
exponent draw and uniform choices on the free coordinates. -/
theorem exponent_and_uniform_predecessor_weight (P : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (((p:ℝ)-1)*((p:ℝ)⁻¹)^(e p+1))*((p:ℝ)-1)⁻¹) =
      1 / (∏ p ∈ P, (p:ℝ)^(e p+1)) := by
  rw [one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p h
  have hp' : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  have h0 : (p:ℝ)-1 ≠ 0 := by linarith
  rw [← inv_pow, mul_comm ((p:ℝ)-1), mul_assoc, mul_inv_cancel₀ h0, mul_one]

#print axioms exponentMass_tsum
#print axioms finite_independent_exponent_mass
#print axioms exponent_and_uniform_predecessor_weight
end
end QuantitativePratt
