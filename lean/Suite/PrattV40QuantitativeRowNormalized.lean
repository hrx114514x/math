import Suite.PrattV40QuantitativeProductLaw
import Suite.PrattV40QuantitativeRowExact
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.ENNReal.BigOperators

namespace QuantitativePratt
open scoped ENNReal BigOperators
noncomputable section

theorem exponent_product_mass_on_fintype {D : Type*} [Fintype D] (p : D → ℝ)
    (hp : ∀ i, 1 < p i) :
    (∑' k : D → ℕ, ∏ i : D, exponentMass (p i) (k i)) = 1 := by
  classical
  let E := Fintype.equivFin D
  let F := Equiv.arrowCongr E (Equiv.refl ℕ)
  rw [← F.symm.tsum_eq (fun k => ∏ i : D, exponentMass (p i) (k i))]
  have he (k : Fin (Fintype.card D) → ℕ) :
      (∏ i : D, exponentMass (p i) ((F.symm k) i)) =
        ∏ j : Fin (Fintype.card D), exponentMass (p (E.symm j)) (k j) := by
    apply Fintype.prod_equiv E
    intro i
    simp [F]
  simp_rw [he]
  exact finite_independent_exponent_mass _ (fun j => p (E.symm j)) (fun j => hp (E.symm j))

def actualSmoothMultiplier {P : Finset ℕ} (b : Pratt.PrattFKLState P)
    (k : Pratt.prattFKLRowSupport b → ℕ) : ℕ :=
  ∏ p : Pratt.prattFKLRowSupport b, p.val.val ^ (k p+1)

theorem actual_smooth_multiplier_support {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (b : Pratt.PrattFKLState P) (k : Pratt.prattFKLRowSupport b → ℕ) (p : P) :
    p ∈ Pratt.prattFKLRowSupport b ↔ p.val ∣ actualSmoothMultiplier b k := by
  classical
  unfold actualSmoothMultiplier
  constructor
  · intro h
    let j : ↥(Pratt.prattFKLRowSupport b) := ⟨p,h⟩
    have hh : p.val ∣ j.val.val^(k j+1) := dvd_pow_self _ (Nat.succ_ne_zero (k j))
    exact hh.trans (Finset.dvd_prod_of_mem
      (fun a : Pratt.prattFKLRowSupport b => a.val.val ^ (k a+1)) (Finset.mem_univ j))
  · intro hd
    obtain ⟨q,_,hq⟩ := ((hP p.val p.property).prime.dvd_finset_prod_iff _).mp hd
    have he := Nat.prime_eq_prime_of_dvd_pow (hP p.val p.property)
      (hP q.val.val q.val.property) hq
    have h : p = q.val := Subtype.ext he
    exact h.symm ▸ q.property

/-- Literal row normalization of the finite smooth backwards kernel
parameterized by its genuine independent exponent vectors. For each
vector it sums all actual eligible predecessor states with weight 1/m. -/
theorem actual_smooth_fkl_row_normalized (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : Pratt.PrattFKLState P) :
    (∑' k : Pratt.prattFKLRowSupport b → ℕ,
      ENNReal.ofReal (((Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k)).card : ℝ) /
        (actualSmoothMultiplier b k : ℝ))) = 1 := by
  classical
  let D := Pratt.prattFKLRowSupport b
  have h0 (i : D) : (1:ℝ) < i.val.val := by exact_mod_cast (hP i.val.val i.val.property).one_lt
  have hrow (k : D → ℕ) :
      ENNReal.ofReal (((Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k)).card : ℝ) /
        (actualSmoothMultiplier b k : ℝ)) =
          ∏ i : D, exponentMass (i.val.val:ℝ) (k i) := by
    rw [actual_smooth_predecessor_card P hP b _ (actual_smooth_multiplier_support hP b k)]
    have hprod : (∏ p ∈ D, (p.val-1)) = ∏ p : D, (p.val.val-1) :=
      (Finset.prod_coe_sort D (fun p : P => p.val-1)).symm
    rw [show (∏ p ∈ Pratt.prattFKLRowSupport b, (p.val-1)) = _ from hprod]
    unfold actualSmoothMultiplier exponentMass
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
      (sub_nonneg.mpr (h0 i).le) (pow_nonneg (by positivity) _))]
    congr 1
    push_cast only [Nat.cast_prod,Nat.cast_pow]
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h1 : 1 ≤ i.val.val := (hP i.val.val i.val.property).one_lt.le
    rw [Nat.cast_sub h1, Nat.cast_one,div_eq_mul_inv,inv_pow]
  change (∑' k : D → ℕ, ENNReal.ofReal
    (((Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k)).card:ℝ)/(actualSmoothMultiplier b k:ℝ))) = 1
  simp_rw [hrow]
  exact exponent_product_mass_on_fintype _ h0

#print axioms exponent_product_mass_on_fintype
#print axioms actual_smooth_multiplier_support
#print axioms actual_smooth_fkl_row_normalized
end
end QuantitativePratt
