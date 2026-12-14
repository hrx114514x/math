import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Two exact components of the high-moment sieve in supplements/pratt/pratt.tex:
the residue permutation and the primitive-frequency denominator restriction.
The Fourier moment estimate, error terms, and the subsequent weighted-sieve
bounds are not formalized here.
-/
namespace Pratt
open scoped BigOperators

/-- The draft extends the negative reciprocal permutation to all residues;
in Lean zero's field inverse is zero, so the same formula handles zero. -/
def negInvPerm (p : ℕ) [Fact p.Prime] : ZMod p ≃ ZMod p where
  toFun x := - x⁻¹
  invFun x := - x⁻¹
  left_inv x := by simp
  right_inv x := by simp

theorem negInvPerm_zero (p : ℕ) [Fact p.Prime] : negInvPerm p 0 = 0 := by
  simp [negInvPerm]

theorem negInvPerm_solves (p : ℕ) [Fact p.Prime] {q m : ZMod p} (hq : q ≠ 0) :
    m * q + 1 = 0 ↔ m = negInvPerm p q := by
  constructor
  · intro hm
    have hm' : m * q = -1 := eq_neg_of_add_eq_zero_left hm
    have ht := congrArg (fun z => z * q⁻¹) hm'
    simpa [mul_assoc, hq, negInvPerm] using ht
  · intro hm
    simp [hm,negInvPerm,hq]

/-- Product version, so restricting a tuple to any subset of the local
coordinates commutes with taking the extended negative reciprocal. -/
def coordinatePerm {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime] :
    ((i : ι) → ZMod (p i)) ≃ ((i : ι) → ZMod (p i)) :=
  Equiv.piCongrRight (fun i => negInvPerm (p i))

theorem coordinate_equation {ι : Type*} (p : ι → ℕ) [∀ i, Fact (p i).Prime]
    (x : (i : ι) → ZMod (p i)) (i : ι) :
    coordinatePerm p x i = negInvPerm (p i) (x i) := rfl

/-- The congruence Σ aᵢ/rᵢ ∈ ℤ in the draft is written with common
denominator D here. With primitive frequencies and p² ∤ D, a prime p
appearing in one denominator must appear in another. This statement does not
assume relaxed primitivity: it is the step BEFORE primitivity is relaxed. -/
theorem primitive_denominator_prime_repeats {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a r : ι → ℕ) (D p : ℕ) (i : ι)
    (hi : i ∈ s) (hp : p.Prime) (hpi : p ∣ r i) (hpD : p ∣ D)
    (hsq : ¬ p * p ∣ D) (hr : ∀ j ∈ s, r j ∣ D)
    (hc : ∀ j ∈ s, (a j).Coprime (r j))
    (hfreq : D ∣ ∑ j ∈ s, a j * (D / r j)) :
    ∃ j ∈ s, j ≠ i ∧ p ∣ r j := by
  by_contra! h
  have hcalc (j : ι) (hj : j ∈ s) : D / r j * r j = D :=
    Nat.div_mul_cancel (hr j hj)
  have hother : p ∣ ∑ j ∈ s.erase i, a j * (D / r j) := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hd : p ∣ D / r j * r j := by rw [hcalc j hjs]; exact hpD
    rcases hp.dvd_mul.mp hd with hpj | hpj
    · exact dvd_mul_of_dvd_right hpj _
    · exact False.elim (h j hjs hne hpj)
  have htotal : p ∣ ∑ j ∈ s, a j * (D / r j) := hpD.trans hfreq
  rw [← Finset.sum_erase_add _ _ hi] at htotal
  have hsingle : p ∣ a i * (D / r i) := by
    simpa [Nat.add_sub_cancel_left] using (Nat.dvd_sub htotal hother)
  rcases hp.dvd_mul.mp hsingle with ha | hb
  · have h1 : p ∣ 1 := by
      have hg := Nat.dvd_gcd ha hpi
      simpa [Nat.coprime_iff_gcd_eq_one.mp (hc i hi)] using hg
    exact hp.not_dvd_one h1
  · apply hsq
    rw [← hcalc i hi]
    exact mul_dvd_mul hb hpi

#print axioms negInvPerm_solves
#print axioms primitive_denominator_prime_repeats
end Pratt
