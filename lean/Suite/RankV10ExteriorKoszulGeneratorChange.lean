import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic
namespace PPTRank

/-- Koszul differential as multiplication by the equation vector in the
exterior algebra. This form makes actual invertible row changes functorial. -/
def exteriorKoszulDifferential {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (w : M) : ExteriorAlgebra R M→ₗ[R] ExteriorAlgebra R M where
  toFun z := ExteriorAlgebra.ι R w*z
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem exterior_koszul_differential_square_zero
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (w : M) (z : ExteriorAlgebra R M) :
    exteriorKoszulDifferential w (exteriorKoszulDifferential w z)=0 := by
  change ExteriorAlgebra.ι R w*(ExteriorAlgebra.ι R w*z)=0
  rw [←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]

theorem exterior_koszul_map_preserves_degree
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M→ₗ[R] N) (n : ℕ) (z : ExteriorAlgebra R M)
    (hz : z∈⋀[R]^n M) : ExteriorAlgebra.map f z∈⋀[R]^n N := by
  have H : Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R n (M:=M))) ≤
      (⋀[R]^n N).comap (ExteriorAlgebra.map f).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti R n a)∈⋀[R]^n N
    rw [ExteriorAlgebra.map_apply_ιMulti]
    exact ExteriorAlgebra.ιMulti_range R n ⟨_,rfl⟩
  rw [ExteriorAlgebra.ιMulti_span_fixedDegree] at H
  exact H hz

theorem exterior_koszul_generator_change_commutes
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M→ₗ[R] N) (w : M) (z : ExteriorAlgebra R M) :
    ExteriorAlgebra.map f (exteriorKoszulDifferential w z)=
      exteriorKoszulDifferential (f w) (ExteriorAlgebra.map f z) := by
  change ExteriorAlgebra.map f (ExteriorAlgebra.ι R w*z)=ExteriorAlgebra.ι R (f w)*_
  rw [map_mul,ExteriorAlgebra.map_apply_ι]

/-- Exact same homogeneous image on cycles under a true invertible
change of generators; not just equality of their ideals. -/
theorem exterior_koszul_primitive_transport_under_invertible_generators
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M≃ₗ[R] N) (w : M) (n : ℕ) (z : ExteriorAlgebra R M)
    (h : ∃ y∈⋀[R]^n N,
      exteriorKoszulDifferential (e w) y=ExteriorAlgebra.map e.toLinearMap z) :
    ∃ y∈⋀[R]^n M,exteriorKoszulDifferential w y=z := by
  obtain ⟨y,hy,hEq⟩ := h
  refine ⟨ExteriorAlgebra.map e.symm.toLinearMap y,exterior_koszul_map_preserves_degree _ _ _ hy,?_⟩
  have H := congrArg (ExteriorAlgebra.map e.symm.toLinearMap) hEq
  rw [exterior_koszul_generator_change_commutes] at H
  change exteriorKoszulDifferential (e.symm (e w)) _ =
    (AlgHom.comp (ExteriorAlgebra.map e.symm.toLinearMap) (ExteriorAlgebra.map e.toLinearMap)) z at H
  have hcomp : e.symm.toLinearMap.comp e.toLinearMap=LinearMap.id := by ext a; exact e.symm_apply_apply a
  rw [e.symm_apply_apply,ExteriorAlgebra.map_comp_map,hcomp,ExteriorAlgebra.map_id] at H
  exact H


#print axioms exterior_koszul_differential_square_zero
#print axioms exterior_koszul_primitive_transport_under_invertible_generators
end PPTRank
