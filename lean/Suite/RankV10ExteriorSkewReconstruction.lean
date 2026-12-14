import Suite.RankV10ExteriorCoordinateDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 300000

private noncomputable def skewPairRightMap {I : Type*} [Fintype I]
    (u : skewCoordinateSubspace I) : skewCoordinateSubspace I →ₗ[ℂ] ℂ where
  toFun v := coordinateHermitianPairing (u : I × I → ℂ) (v : I × I → ℂ)
  map_add' := by
    intro v w
    simp only [coordinateHermitianPairing,Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    simp only [coordinateHermitianPairing,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Reconstruction in the actual skew coordinate basis, whose
normalization is 2 rather than 1. -/
theorem skew_coordinate_basis_reconstruction
    {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]
    (w : P → skewCoordinateSubspace I) (hw : LinearIndependent ℂ w)
    (hspan : Submodule.span ℂ (Set.range w) = ⊤)
    (hpair : ∀ p q, coordinateHermitianPairing (w p : I × I → ℂ) (w q : I × I → ℂ) =
      if p=q then 2 else 0) (z : skewCoordinateSubspace I) :
    (∑ p, (coordinateHermitianPairing (w p : I × I → ℂ) (z : I × I → ℂ)/2) • w p) = z := by
  classical
  let b : Basis P ℂ (skewCoordinateSubspace I) := Basis.mk hw (le_of_eq hspan.symm)
  have hb : (b : P → skewCoordinateSubspace I) = w := Basis.coe_mk _ _
  have he := b.sum_equivFun z
  rw [hb] at he
  have hn (p : P) : coordinateHermitianPairing (w p : I × I → ℂ) (z : I × I → ℂ) / 2 = b.equivFun z p := by
    let f := skewPairRightMap (w p)
    have hf := congrArg f he
    change f (∑ j, b.equivFun z j • w j) = f z at hf
    simp only [map_sum,map_smul,smul_eq_mul] at hf
    have hall (q : P) : f (w q) = if p=q then (2:ℂ) else 0 := hpair p q
    simp only [hall,mul_ite,mul_zero] at hf
    have hs := Finset.sum_eq_single p (s := (Finset.univ : Finset P))
      (f := fun j => if p=j then b.equivFun z j*(2:ℂ) else 0)
      (fun j _ hj => if_neg (Ne.symm hj)) (by simp)
    rw [hs] at hf
    have H : b.equivFun z p * (2:ℂ) = f z := by simpa using hf
    change b.equivFun z p * (2:ℂ) = coordinateHermitianPairing (w p : I × I → ℂ) (z : I × I → ℂ) at H
    exact (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mpr H.symm
  simpa only [hn] using he

#print axioms skew_coordinate_basis_reconstruction
end PPTRank
