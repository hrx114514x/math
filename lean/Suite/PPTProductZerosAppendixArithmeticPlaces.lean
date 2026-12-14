import Suite.PPTProductZerosAppendixActualGaloisConditional
import Suite.PPTProductZerosAppendixIntegralClosureRootReduction
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Finiteness.Cardinality

open scoped NumberField
open Polynomial
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 800000

/-- A literal prime of the integers in K over a rational prime. -/
structure AppendixArithmeticPlace (K : Type) [Field K] (q : ℕ) where
  prime : Ideal (𝓞 K)
  maximal : prime.IsMaximal
  over : prime.comap (algebraMap ℤ (𝓞 K)) = Ideal.span ({(q:ℤ)} : Set ℤ)

theorem appendix_arithmetic_place_exists (K : Type) [Field K] [NumberField K]
    (q : ℕ) [Fact q.Prime] : Nonempty (AppendixArithmeticPlace K q) := by
  let P : Ideal ℤ := Ideal.span ({(q:ℤ)} : Set ℤ)
  have hq : q.Prime := Fact.out
  have nz : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have pz : P ≠ ⊥ := fun h => nz (Ideal.span_singleton_eq_bot.mp h)
  have pp : P.IsPrime := (Ideal.span_singleton_prime nz).mpr ((Nat.prime_iff_prime_int).mp hq)
  letI : P.IsMaximal := pp.isMaximal pz
  obtain ⟨Q, hm, ho⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral (p:=P) (𝓞 K)
  letI := ho
  exact ⟨⟨Q,hm,(Ideal.over_def Q P).symm⟩⟩

abbrev AppendixResidueField {K : Type} [Field K] {q : ℕ} (a : AppendixArithmeticPlace K q) :=
  (𝓞 K) ⧸ a.prime

instance appendixResidueFieldField {K : Type} [Field K] {q : ℕ} (a : AppendixArithmeticPlace K q) :
    Field (AppendixResidueField a) :=
  letI := a.maximal
  Ideal.Quotient.field a.prime

def appendixResidueReduction {K : Type} [Field K] {q : ℕ} (a : AppendixArithmeticPlace K q) :
    (𝓞 K) →+* AppendixResidueField a := Ideal.Quotient.mk a.prime

theorem appendix_residue_reduction_surjective {K : Type} [Field K] {q : ℕ}
    (a : AppendixArithmeticPlace K q) : Function.Surjective (appendixResidueReduction a) :=
  Ideal.Quotient.mk_surjective

instance appendixResidueChar {K : Type} [Field K] {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace K q) : CharP (AppendixResidueField a) q := by
  apply (CharP.charP_iff_prime_eq_zero (R:=AppendixResidueField a) Fact.out).mpr
  rw [← map_natCast (appendixResidueReduction a)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hp : (q:ℤ) ∈ a.prime.comap (algebraMap ℤ (𝓞 K)) := by
    rw [a.over]
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa using hp

instance appendixResidueAlgebra {K : Type} [Field K] {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace K q) : Algebra (ZMod q) (AppendixResidueField a) :=
  (ZMod.castHom (dvd_refl q) (AppendixResidueField a)).toAlgebra

instance appendixResidueFinite {K : Type} [Field K] [NumberField K] {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace K q) : Finite (AppendixResidueField a) := by
  have qm : Module.Finite ℤ (AppendixResidueField a) :=
    Module.Finite.of_surjective ((appendixResidueReduction a).toIntAlgHom.toLinearMap)
      (appendix_residue_reduction_surjective a)
  letI : Module.Finite (ZMod q) (AppendixResidueField a) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod q) (AppendixResidueField a)
  exact Module.finite_of_finite (ZMod q)

abbrev PencilAppendixCharZeroSplittingField := pencilAppendixRationalPoly.SplittingField

instance pencilAppendixSplittingNumberField : NumberField PencilAppendixCharZeroSplittingField where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

local instance appendixPlacesPrime61 : Fact (Nat.Prime 61) := ⟨by decide⟩
local instance appendixPlacesPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem pencil_appendix_places_61_11 :
    Nonempty (AppendixArithmeticPlace PencilAppendixCharZeroSplittingField 61) ∧
    Nonempty (AppendixArithmeticPlace PencilAppendixCharZeroSplittingField 11) :=
  ⟨appendix_arithmetic_place_exists _ _, appendix_arithmetic_place_exists _ _⟩

/-- Exact reduction of the integral copy of the paper polynomial agrees with
its already verified prime-field reduction pushed to this residue field. -/
theorem pencil_appendix_arithmetic_place_polynomial_reduction {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace PencilAppendixCharZeroSplittingField q) :
    (pencilAppendixPoly.map (algebraMap ℤ (𝓞 PencilAppendixCharZeroSplittingField))).map
      (appendixResidueReduction a) =
    (pencilAppendixModPoly q).map (algebraMap (ZMod q) (AppendixResidueField a)) := by
  unfold pencilAppendixModPoly
  rw [Polynomial.map_map,Polynomial.map_map]
  congr 1
  exact (RingHom.eq_intCast' _).trans (RingHom.eq_intCast' _).symm

theorem pencil_appendix_integral_splitting :
    pencilAppendixPoly.Splits (algebraMap ℤ PencilAppendixCharZeroSplittingField) := by
  have h := SplittingField.splits pencilAppendixRationalPoly
  change (pencilAppendixPoly.map (algebraMap ℤ ℚ)).Splits
      (algebraMap ℚ PencilAppendixCharZeroSplittingField) at h
  rwa [Polynomial.splits_map_iff] at h

theorem pencil_appendix_residue_polynomial_split {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace PencilAppendixCharZeroSplittingField q) :
    (pencilAppendixModPoly q).Splits (algebraMap (ZMod q) (AppendixResidueField a)) := by
  let p := pencilAppendixPoly.map (algebraMap ℤ (𝓞 PencilAppendixCharZeroSplittingField))
  let ρ := appendixResidueReduction a
  have h : p.roots.card = p.natDegree :=
    appendix_integral_closure_monic_complete_roots _ pencil_appendix_poly_degree_and_monic.2
      pencil_appendix_integral_splitting
  rw [← splits_id_iff_splits, splits_iff_card_roots,
    ← pencil_appendix_arithmetic_place_polynomial_reduction a]
  change (p.map ρ).roots.card = (p.map ρ).natDegree
  have hm : p.Monic := pencil_appendix_poly_degree_and_monic.2.map _
  rw [appendix_reduce_split_monic_roots ρ p hm h, Multiset.card_map,hm.natDegree_map,h]

#print axioms appendix_arithmetic_place_exists
#print axioms appendixResidueFinite
#print axioms pencil_appendix_places_61_11
#print axioms pencil_appendix_residue_polynomial_split
end
end LeanSuite.PPTSlot

