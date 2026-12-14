import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
namespace PPTRank

/-- Genuine product coordinates on a direct sum sitting inside an
ambient module. This is the affine tangent/normal coordinate split. -/
noncomputable def submoduleDirectSumCoordinateEquiv
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (L N Q : Submodule ℂ A) (hQ : L⊔N=Q) (hd : Disjoint L N) :
    (L×N)≃ₗ[ℂ] Q := by
  let f : L×N→ₗ[ℂ] A := L.subtype.comp (LinearMap.fst ℂ L N)+N.subtype.comp (LinearMap.snd ℂ L N)
  have hmem (x : L×N) : f x∈Q := by
    rw [←hQ,Submodule.mem_sup]
    exact ⟨x.1,x.1.2,x.2,x.2.2,rfl⟩
  let g := f.codRestrict Q hmem
  have hg : Function.Bijective g := by
    constructor
    · intro x y H
      have h : (x.1:A)+(x.2:A)=(y.1:A)+(y.2:A) := congrArg Subtype.val H
      have hEq : (x.1:A)-(y.1:A)=(y.2:A)-(x.2:A) := by
        calc
          _ = ((x.1:A)+(x.2:A))-((y.1:A)+(x.2:A)) := by abel
          _ = _ := by rw [h]; abel
      have hz : (x.1:A)-(y.1:A)=0 :=
        (Submodule.disjoint_def.mp hd) _ (L.sub_mem x.1.2 y.1.2)
          (hEq ▸ N.sub_mem y.2.2 x.2.2)
      have ha := sub_eq_zero.mp hz
      have hb := sub_eq_zero.mp (hEq.symm.trans hz)
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb.symm)
    · intro z
      have h : (z:A)∈L⊔N := hQ.symm ▸ z.2
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h
      refine ⟨(⟨a,ha⟩,⟨b,hb⟩),?_⟩
      exact Subtype.ext he
  exact LinearEquiv.ofBijective g hg

theorem submodule_direct_sum_coordinate_equiv_apply
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (L N Q : Submodule ℂ A) (hQ : L⊔N=Q) (hd : Disjoint L N) (x : L×N) :
    (submoduleDirectSumCoordinateEquiv L N Q hQ hd x:A)=x.1+x.2 := rfl

#print axioms submodule_direct_sum_coordinate_equiv_apply
end PPTRank
