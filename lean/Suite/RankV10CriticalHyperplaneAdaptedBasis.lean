import Suite.RankV10ActualCriticalSegreNormalDecomposition
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.Basic
namespace PPTRank
open scoped BigOperators

/-- A nonzero functional can be made the literal first coordinate,
so its powers are single first-coordinate Laurent monomials. -/
theorem critical_hyperplane_has_literal_coordinate_basis
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (l : A→ₗ[ℂ] ℂ) (hl : l≠0) :
    ∃ b : Basis (PUnit ⊕ Fin (Module.finrank ℂ (LinearMap.ker l))) ℂ A,
      ∀ x,b.repr x (Sum.inl PUnit.unit)=l x := by
  classical
  have h : ∃ u,l u≠0 := by
    apply Classical.byContradiction
    intro H
    apply hl
    ext x
    exact Classical.byContradiction fun hn => H ⟨x,hn⟩
  obtain ⟨u,hu⟩ := h
  let v := (l u)⁻¹ • u
  have hv : l v=1 := by
    dsimp [v]
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  let Q := LinearMap.ker l
  let D : A→ₗ[ℂ] A := LinearMap.id-(LinearMap.toSpanSingleton ℂ A v).comp l
  have hD (x : A) : D x=x-l x • v := rfl
  have hDQ (x : A) : D x∈Q := by
    change l (D x)=0
    rw [hD,map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]
  let G := D.codRestrict Q hDQ
  let T : A→ₗ[ℂ] ℂ×Q := l.prod G
  have hT : Function.Bijective T := by
    constructor
    · intro x y h
      have h₁ : l x=l y := congrArg Prod.fst h
      have h₂ : D x=D y := congrArg (fun z : ℂ×Q => (z.2:A)) h
      rw [hD,hD,h₁] at h₂
      have H := congrArg (fun z => z+l y • v) h₂
      simpa using H
    · rintro ⟨c,q⟩
      refine ⟨c • v+(q:A),?_⟩
      have hQ : l (q:A)=0 := q.2
      have E : l (c • v+(q:A))=c := by
        rw [map_add,map_smul,hv,hQ,smul_eq_mul,mul_one,add_zero]
      apply Prod.ext
      · exact E
      · apply Subtype.ext
        change D (c • v+(q:A))=(q:A)
        rw [hD,E]
        abel
  let e := LinearEquiv.ofBijective T hT
  let b := ((Basis.singleton PUnit ℂ).prod (Module.finBasis ℂ Q)).map e.symm
  refine ⟨b,fun x => ?_⟩
  change (((Basis.singleton PUnit ℂ).prod (Module.finBasis ℂ Q)).map e.symm).repr x
      (Sum.inl PUnit.unit)=l x
  rw [Basis.map_repr,LinearEquiv.symm_symm]
  change ((Basis.singleton PUnit ℂ).prod (Module.finBasis ℂ Q)).repr (e x) (Sum.inl PUnit.unit)=l x
  rw [Basis.prod_repr_inl,Basis.singleton_repr]
  rfl

#print axioms critical_hyperplane_has_literal_coordinate_basis
end PPTRank
