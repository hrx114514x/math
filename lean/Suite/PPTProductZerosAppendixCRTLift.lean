import Suite.PPTProductZerosAppendixResidueRestriction

open scoped NumberField BigOperators
namespace LeanSuite.PPTSlot
noncomputable section
set_option maxHeartbeats 600000

/-- A finite CRT idempotent on the listed residue factors, built explicitly
as a product of separators. The auxiliary maximal ideals may repeat. -/
theorem appendix_finite_crt_separator {R I : Type} [CommRing R] [Fintype I]
    (P : Ideal R) [P.IsMaximal] (Q : I → Ideal R)
    (qm : ∀ i, (Q i).IsMaximal) (neq : ∀ i, P ≠ Q i) :
    ∃ e : R, Ideal.Quotient.mk P e = 1 ∧ ∀ i, e ∈ Q i := by
  classical
  have sep (i : I) : ∃ e : R, Ideal.Quotient.mk P e = 1 ∧ e ∈ Q i := by
    letI := qm i
    obtain ⟨a,ha,b,hb,he⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_of_isMaximal (neq i))
    refine ⟨b,?_,hb⟩
    have h := congrArg (Ideal.Quotient.mk P) he
    simpa only [map_add,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add] using h
  choose f hf using sep
  refine ⟨∏ i, f i, ?_, fun i=>?_⟩
  · rw [map_prod]
    simp [fun i => (hf i).1]
  · letI : (Q i).IsPrime := (qm i).isPrime
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨i,Finset.mem_univ _, (hf i).2⟩

theorem appendix_finite_crt_lift {R I : Type} [CommRing R] [Fintype I]
    (P : Ideal R) [P.IsMaximal] (Q : I → Ideal R)
    (qm : ∀ i, (Q i).IsMaximal) (neq : ∀ i, P ≠ Q i) (y : R ⧸ P) :
    ∃ x : R, Ideal.Quotient.mk P x = y ∧ ∀ i, x ∈ Q i := by
  obtain ⟨e,ep,eq⟩ := appendix_finite_crt_separator P Q qm neq
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨e*r,?_ ,fun i => (Q i).mul_mem_right r (eq i)⟩
  rw [map_mul,ep,hr,one_mul]

theorem appendix_preserves_iff_comap {K : Type} [Field K] [NumberField K] {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace K q) (σ : K ≃ₐ[ℚ] K) :
    appendixDecompositionPreserves a σ ↔
      a.prime.comap (appendixRestrictionToIntegers σ).toRingHom = a.prime := by
  let f := appendixRestrictionToIntegers σ
  change a.prime.map f.toRingHom = a.prime ↔ a.prime.comap f.toRingHom = a.prime
  constructor
  · intro h
    calc
      _ = (a.prime.map f.toRingHom).comap f.toRingHom := congrArg (Ideal.comap f.toRingHom) h.symm
      _ = _ := Ideal.comap_map_of_bijective f.toRingHom f.bijective
  · intro h
    calc
      _ = (a.prime.comap f.toRingHom).map f.toRingHom := congrArg (Ideal.map f.toRingHom) h.symm
      _ = _ := Ideal.map_comap_of_surjective f.toRingHom f.surjective _

/-- Actual CRT lift in the integers of the number field: any automorphism
not preserving P sends the lift to an element with zero residue at P. -/
theorem appendix_residue_lift_zero_on_other_conjugate_primes
    {K : Type} [Field K] [NumberField K] {q : ℕ} [Fact q.Prime]
    (a : AppendixArithmeticPlace K q) (y : AppendixResidueField a) :
    ∃ x : 𝓞 K, appendixResidueReduction a x = y ∧
      ∀ σ : K ≃ₐ[ℚ] K, ¬ appendixDecompositionPreserves a σ →
        appendixResidueReduction a (appendixRestrictionToIntegers σ x) = 0 := by
  classical
  letI := a.maximal
  let I := {σ : K ≃ₐ[ℚ] K // ¬ appendixDecompositionPreserves a σ}
  letI : Fintype I := Fintype.ofFinite I
  let Q : I → Ideal (𝓞 K) := fun σ => a.prime.comap (appendixRestrictionToIntegers σ.val).toRingHom
  have qm (σ : I) : (Q σ).IsMaximal := by
    exact Ideal.comap_isMaximal_of_surjective _ (appendixRestrictionToIntegers σ.val).surjective
  have neq (σ : I) : a.prime ≠ Q σ := fun h =>
    σ.property ((appendix_preserves_iff_comap a σ.val).mpr h.symm)
  obtain ⟨x,hx,hq⟩ := appendix_finite_crt_lift a.prime Q qm neq y
  exact ⟨x,hx,fun σ hs => Ideal.Quotient.eq_zero_iff_mem.mpr (hq ⟨σ,hs⟩)⟩

#print axioms appendix_finite_crt_separator
#print axioms appendix_residue_lift_zero_on_other_conjugate_primes
end
end LeanSuite.PPTSlot
