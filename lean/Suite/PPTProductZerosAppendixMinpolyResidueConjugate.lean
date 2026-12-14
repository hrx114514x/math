import Suite.PPTProductZerosAppendixResidueRestriction
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Finite.GaloisField

open scoped NumberField
open Polynomial

namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [NumberField K] [Normal ℚ K] {q : ℕ} [Fact q.Prime]

/-- In a normal number field, the image of the residue of any integral x under any
prime-field automorphism is the residue of some conjugate. No place stabilization is assumed here. -/
theorem appendix_residue_automorphism_value_is_conjugate
    (a : AppendixArithmeticPlace K q) (x : 𝓞 K)
    (τ : AppendixResidueField a ≃ₐ[ZMod q] AppendixResidueField a) :
    ∃ σ : K ≃ₐ[ℚ] K, appendixResidueReduction a (appendixRestrictionToIntegers σ x) =
      τ (appendixResidueReduction a x) := by
  classical
  let R := 𝓞 K
  let k := AppendixResidueField a
  let ρ := appendixResidueReduction a
  letI : NoZeroSMulDivisors (ZMod q) k := ⟨fun h => by
    rw [Algebra.smul_def,mul_eq_zero] at h
    exact h.imp (fun e => (algebraMap (ZMod q) k).injective (e.trans (map_zero _).symm)) id⟩
  let f := minpoly ℤ x
  let fI := f.map (algebraMap ℤ R)
  let fQ := f.map (algebraMap ℤ ℚ)
  let fF := f.map (Int.castRingHom (ZMod q))
  have hm : f.Monic := minpoly.monic x.isIntegral
  have E : minpoly ℚ (x:K) = fQ :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ K x.isIntegral
  have spl : f.Splits (algebraMap ℤ K) := by
    have s : (minpoly ℚ (x:K)).Splits (algebraMap ℚ K) := Normal.splits (inferInstance : Normal ℚ K) _
    rw [E] at s
    change (f.map (algebraMap ℤ ℚ)).Splits (algebraMap ℚ K) at s
    rw [splits_map_iff, ← IsScalarTower.algebraMap_eq ℤ ℚ K] at s
    exact s
  have H : fI.roots.card = fI.natDegree :=
    appendix_integral_closure_monic_complete_roots f hm spl
  have red : fI.map ρ = fF.map (algebraMap (ZMod q) k) := by
    change (f.map (algebraMap ℤ R)).map ρ = (f.map (Int.castRingHom (ZMod q))).map _
    rw [Polynomial.map_map,Polynomial.map_map]
    congr 1
    exact (RingHom.eq_intCast' _).trans (RingHom.eq_intCast' _).symm
  have y0 : (fI.map ρ).eval (ρ x) = 0 := by
    change ((f.map (algebraMap ℤ R)).map ρ).eval (ρ x) = 0
    rw [Polynomial.map_map,Polynomial.eval_map]
    have c : ρ.comp (algebraMap ℤ R) = algebraMap ℤ k :=
      (RingHom.eq_intCast' _).trans (RingHom.eq_intCast' _).symm
    rw [c, ← Polynomial.aeval_def]
    exact minpoly.aeval_algHom ℤ ρ.toIntAlgHom x
  have rr : ρ x ∈ fF.rootSet k := by
    apply (mem_rootSet_of_ne (hm.map _).ne_zero).mpr
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← red]
    exact y0
  have rF := Polynomial.rootSet_mapsTo (p:=fF) τ.toAlgHom rr
  have rz : τ (ρ x) ∈ (fI.map ρ).roots := by
    apply (mem_roots ((hm.map _).map _).ne_zero).mpr
    rw [IsRoot,red,Polynomial.eval_map, ← Polynomial.aeval_def]
    exact aeval_eq_zero_of_mem_rootSet rF
  rw [appendix_reduce_split_monic_roots ρ fI (hm.map _) H] at rz
  obtain ⟨z,hz,hρ⟩ := Multiset.mem_map.mp rz
  have hze : aeval (z:K) fQ = 0 := by
    have h0 : fI.eval z = 0 := (mem_roots (hm.map _).ne_zero).mp hz
    have ha : aeval z f = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact h0
    change aeval (z:K) (f.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    change aeval ((IsScalarTower.toAlgHom ℤ R K) z) f = 0
    rw [Polynomial.aeval_algHom_apply, ha, map_zero]
  have e : minpoly ℚ (z:K) = minpoly ℚ (x:K) :=
    (minpoly.eq_of_irreducible_of_monic (E ▸ minpoly.irreducible
      (Algebra.IsIntegral.isIntegral (x:K))) hze (hm.map _)).symm.trans E.symm
  obtain ⟨σ,hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit K).mp e
  have hxz : appendixRestrictionToIntegers σ x = z := NumberField.RingOfIntegers.ext hσ
  exact ⟨σ,by rw [hxz,hρ]⟩

#print axioms appendix_residue_automorphism_value_is_conjugate
end
end LeanSuite.PPTSlot
