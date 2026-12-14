import Suite.PPTProductZerosAppendixModularPatternsExact
import Mathlib.GroupTheory.Perm.Cycle.Type

open Polynomial Equiv Equiv.Perm
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 700000

private theorem appendix_frobenius_power_apply (q : ℕ) [Fact q.Prime]
    (L : Type) [Field L] [Algebra (ZMod q) L] [Algebra.IsAlgebraic (ZMod q) L]
    (n : ℕ) (x : L) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) L)^n) x = x^(q^n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) L)^n)
      ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) L) x) = _
    rw [ih]
    have e : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) L x = x^q := by
      simp [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
    rw [e, ← pow_mul, pow_succ']

/-- Literal degree-to-period statement for every root of an irreducible
polynomial over a prime field, inside any extension field. -/
theorem appendix_prime_field_root_exact_frobenius_period (q : ℕ) [Fact q.Prime]
    (L : Type) [Field L] [Algebra (ZMod q) L] (f : (ZMod q)[X])
    (irr : Irreducible f) (z : L) (h : aeval z f = 0) (n : ℕ) :
    z^(q^n) = z ↔ f.natDegree ∣ n := by
  classical
  letI : Fact (Irreducible f) := ⟨irr⟩
  let E := AdjoinRoot f
  let bb := AdjoinRoot.powerBasis irr.ne_zero
  letI : FiniteDimensional (ZMod q) E := bb.finite
  letI : Finite E := FiniteDimensional.fintypeOfFintype (ZMod q) (M:=E)
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) E
  let x : E := AdjoinRoot.root f
  let m : E →ₐ[ZMod q] L := AdjoinRoot.liftHom f z h
  have mx : m x = z := AdjoinRoot.liftHom_root _ h
  have oh : orderOf F = f.natDegree :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod q) E).trans (PowerBasis.finrank bb)
  have e : m ((F^n) x) = z^(q^n) := by
    change m (((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) E)^n) x) = _
    rw [appendix_frobenius_power_apply, map_pow, mx]
  rw [← oh, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hz
    have fixed : (F^n) x = x := m.injective (e.trans (hz.trans mx.symm))
    have a : (F^n).toAlgHom = (1 : E ≃ₐ[ZMod q] E).toAlgHom :=
      AdjoinRoot.algHom_ext fixed
    exact DFunLike.ext _ _ fun y => DFunLike.congr_fun a y
  · intro hF
    rw [hF] at e
    exact e.symm.trans mx

variable (q : ℕ) [Fact q.Prime]
variable (L : Type) [Field L] [Algebra (ZMod q) L] [Algebra.IsAlgebraic (ZMod q) L]

/-- Frobenius as an actual permutation of the roots, not the ambient field. -/
def appendixRootFrobenius (p : (ZMod q)[X]) : Perm (p.rootSet L) :=
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) L
  F.toEquiv.subtypeEquiv (fun z =>
    ⟨fun h => Polynomial.rootSet_mapsTo (p:=p) F.toAlgHom h, fun h => by
      have h' := Polynomial.rootSet_mapsTo (p:=p) F.symm.toAlgHom h
      simpa only [AlgEquiv.toEquiv_eq_coe, AlgEquiv.coe_toEquiv, AlgEquiv.coe_algHom,
        AlgEquiv.symm_apply_apply] using h'⟩)

private theorem appendix_root_frobenius_power_coe (p : (ZMod q)[X])
    (n : ℕ) (z : p.rootSet L) :
    (((appendixRootFrobenius q L p)^n) z : L) = (z:L)^(q^n) := by
  rw [← appendix_frobenius_power_apply q L n (z:L)]
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) L
  let P := appendixRootFrobenius q L p
  change ((P^n) z : L) = (F^n) (z:L)
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply]
    change ((P^n) (P z) : L) = (F^n) (F (z:L))
    exact ih (P z)

/-- Exact orbit period in the root set of any polynomial p, given identification
of the irreducible factor having the considered root. -/
theorem appendix_root_frobenius_power_iff_factor_degree
    (p f : (ZMod q)[X]) (irr : Irreducible f)
    (z : p.rootSet L) (hz : aeval (z:L) f = 0) (n : ℕ) :
    ((appendixRootFrobenius q L p)^n) z = z ↔ f.natDegree ∣ n := by
  rw [← Subtype.coe_inj, appendix_root_frobenius_power_coe]
  exact appendix_prime_field_root_exact_frobenius_period q L f irr z hz n

#print axioms appendix_prime_field_root_exact_frobenius_period
#print axioms appendix_root_frobenius_power_iff_factor_degree
end
end LeanSuite.PPTSlot

