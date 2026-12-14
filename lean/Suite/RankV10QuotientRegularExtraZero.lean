import Suite.RankV10ProductZeroDifferential
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Projection

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1900000

/-- Algebraic part of the projection for an extra transverse zero:
if a derivative has rank at least m+1 at a nonzero value, there is an
m-dimensional linear quotient killing that value with surjective projected
derivative. Avoiding all the old normal images at once and global
multiplicity conservation are separate geometric statements. -/
theorem quotient_through_value_with_surjective_derivative
    {V E : Type*}
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (G : V →ₗ[ℂ] E) (z : E) (hz : z ≠ 0) (m : ℕ)
    (hr : m+1 ≤ Module.finrank ℂ (LinearMap.range G)) :
    ∃ (W : Submodule ℂ (E ⧸ Submodule.span ℂ {z})) (Q : E →ₗ[ℂ] W),
      Module.finrank ℂ W = m ∧ Q z = 0 ∧ Function.Surjective (Q.comp G) := by
  classical
  let L := Submodule.span ℂ {z}
  let F := E ⧸ L
  let R := LinearMap.range G
  let T : V →ₗ[ℂ] F := L.mkQ.comp G
  let U := LinearMap.range T
  let S : R →ₗ[ℂ] F := L.mkQ.comp R.subtype
  let K := LinearMap.ker S
  let KtoL : K →ₗ[ℂ] L :=
    (R.subtype.comp K.subtype).codRestrict L (fun k =>
      (Submodule.Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp k.2))
  have hi : Function.Injective KtoL := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : L => (w:E)) h
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have hLine : Module.finrank ℂ L = 1 := finrank_span_singleton hz
  have hRange : LinearMap.range S = U := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨v,hv⟩ := b.2
      exact ⟨v,congrArg L.mkQ hv⟩
    · rintro ⟨v,rfl⟩
      exact ⟨⟨G v,⟨v,rfl⟩⟩,rfl⟩
  have hRank := S.finrank_range_add_finrank_ker
  rw [hRange] at hRank
  have hu : m ≤ Module.finrank ℂ U := by
    change Module.finrank ℂ U + Module.finrank ℂ K = Module.finrank ℂ R at hRank
    change m+1 ≤ Module.finrank ℂ R at hr
    omega
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := U) hu
  let v' : Fin m → F := fun i => v i
  have hv' : LinearIndependent ℂ v' := hv.map' U.subtype (by simp)
  let W := Submodule.span ℂ (Set.range v')
  have hw : W ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (v i).2
  obtain ⟨Y,hY⟩ := Submodule.exists_isCompl W
  let P := W.linearProjOfIsCompl Y hY
  let Q := P.comp L.mkQ
  refine ⟨W,Q,by simpa only [Fintype.card_fin] using finrank_span_eq_card hv',?_,?_⟩
  · have hzL : z ∈ L := Submodule.mem_span_singleton_self z
    have hz0 : L.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hzL
    change P (L.mkQ z) = 0
    rw [hz0,map_zero]
  · intro u
    obtain ⟨b,hb⟩ := hw u.2
    refine ⟨b,?_⟩
    change P (T b) = u
    rw [hb,Submodule.linearProjOfIsCompl_apply_left hY u]

#print axioms quotient_through_value_with_surjective_derivative
end PPTRank
