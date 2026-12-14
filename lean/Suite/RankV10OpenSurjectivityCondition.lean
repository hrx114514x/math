import Suite.RankV10ProductZeroDifferential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Eval

open scoped Matrix BigOperators
namespace PPTRank
set_option maxHeartbeats 2250000

/-- Rank of a specified source image can be forced by one genuine
nonvanishing polynomial condition on projection entries. This is how
a generic normal-preserving projection can also be required to give
a surjective derivative at a specified extra zero. -/
theorem prescribed_source_surjectivity_is_open_condition
    {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (D : V →ₗ[ℂ] E) (m : ℕ)
    (hm : m ≤ Module.finrank ℂ (LinearMap.range D))
    (e : Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    ∃ G : MvPolynomial (Fin m × Fin (Module.finrank ℂ E)) ℂ, G ≠ 0 ∧
      ∀ Q : Fin m × Fin (Module.finrank ℂ E) → ℂ, MvPolynomial.eval Q G ≠ 0 →
        Function.Surjective (((Matrix.of (fun i j => Q (i,j))).mulVecLin.comp
          e.equivFun.toLinearMap).comp D) := by
  classical
  let R := LinearMap.range D
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := R) hm
  let vis (j : Fin m) : E := v j
  let Vr : Matrix (Fin (Module.finrank ℂ E)) (Fin m) ℂ :=
    Matrix.of (fun k j => e.equivFun (vis j) k)
  let Gm : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin (Module.finrank ℂ E)) ℂ) :=
    Matrix.of fun i j => ∑ k, MvPolynomial.X (i,k) * MvPolynomial.C (Vr k j)
  let G := Gm.det
  have hev (Q : Fin m × Fin (Module.finrank ℂ E) → ℂ) :
      MvPolynomial.eval Q G = ((Matrix.of (fun i j => Q (i,j))) * Vr).det := by
    change MvPolynomial.eval Q (Gm.det) = _
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    change MvPolynomial.eval Q (∑ k, MvPolynomial.X (i,k) * MvPolynomial.C (Vr k j)) =
      ∑ k, Q (i,k)*Vr k j
    simp only [map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
  let S : (Fin m → ℂ) →ₗ[ℂ] E := R.subtype.comp (Fintype.linearCombination ℂ v)
  have hS : Function.Injective S := Subtype.val_injective.comp hv.fintypeLinearCombination_injective
  obtain ⟨W,hW⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hS)
  let QW (ij : Fin m × Fin (Module.finrank ℂ E)) := W (e ij.2) ij.1
  have hunit : (Matrix.of (fun i j => QW (i,j))) * Vr = 1 := by
    apply Matrix.ext
    intro i j
    have hh := DFunLike.congr_fun hW (Pi.single j (1:ℂ))
    change W (S (Pi.single j 1)) = Pi.single j 1 at hh
    have hSj : S (Pi.single j 1) = vis j := by
      change (Fintype.linearCombination ℂ v (Pi.single j 1) : E) = v j
      rw [Fintype.linearCombination_apply]
      simp [Pi.single_apply]
    have hvj := congrArg (fun z => W z i) (e.sum_repr (vis j))
    change (W (∑ k, e.repr (vis j) k • e k)) i = W (vis j) i at hvj
    rw [map_sum,Finset.sum_apply] at hvj
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hvj
    rw [hSj] at hh
    change (∑ k, W (e k) i * e.equivFun (vis j) k) = _
    simpa only [mul_comm,e.equivFun_apply,Matrix.one_apply,Pi.single_apply,eq_comm] using
      hvj.trans (congrFun hh i)
  have hG : G ≠ 0 := by
    intro he
    have hh := hev QW
    rw [he,map_zero,hunit,Matrix.det_one] at hh
    exact zero_ne_one hh
  refine ⟨G,hG,fun Q hQ => ?_⟩
  let M : Matrix (Fin m) (Fin (Module.finrank ℂ E)) ℂ := Matrix.of fun i j => Q (i,j)
  have hM : (M * Vr).det ≠ 0 := by simpa only [hev] using hQ
  have hsurj : Function.Surjective (M*Vr).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM))
  intro w
  obtain ⟨y,hy⟩ := hsurj w
  obtain ⟨b,hb⟩ := (Fintype.linearCombination ℂ v y).2
  refine ⟨b,?_⟩
  change M *ᵥ (e.equivFun (D b)) = w
  rw [hb,← hy,← Matrix.mulVec_mulVec]
  apply congrArg M.mulVec
  funext i
  change e.equivFun (S y) i = (Vr *ᵥ y) i
  simp only [S,LinearMap.comp_apply,Fintype.linearCombination_apply,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Vr,Matrix.of_apply,vis,Submodule.coe_subtype]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

#print axioms prescribed_source_surjectivity_is_open_condition
end PPTRank
