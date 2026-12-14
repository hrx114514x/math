import Suite.RankV10ActualOldZeroAffineChart
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PPTRank
set_option maxHeartbeats 2100000
open scoped BigOperators

/-- Translating the finite chart to an old zero gives a genuine
basis with the same two coordinate directions and the old point
as its origin. The ordering agrees with the normal-minor proof. -/
theorem affine_chart_has_basis_at_each_point
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (hA : Module.finrank ℂ A = 3)
    (L : A →ₗ[ℂ] ℂ) (x₀ : A) (hx₀ : L x₀ = 1)
    (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L) (x : Fin 2 → ℂ) :
    ∃ e : Basis (Fin 3) ℂ A,
      e 0 = x₀ + (d x : A) ∧ e 1 = (d (Pi.single 1 1) : A) ∧ e 2 = (d (Pi.single 0 1) : A) := by
  classical
  let u : LinearMap.ker L := d (Pi.single 0 1)
  let v : LinearMap.ker L := d (Pi.single 1 1)
  let a : Fin 3 → A := ![x₀+(d x : A),(v : A),(u : A)]
  have ha : L (a 0) = 1 := by
    change L (x₀+(d x : A)) = 1
    rw [map_add,hx₀,show L (d x : A) = 0 from (d x).2,add_zero]
  have hn (c : Fin 3 → ℂ) (hc : ∑ i, c i • a i = 0) : ∀ i, c i = 0 := by
    have h : c 0 = 0 := by
      have h' := congrArg (fun v : A => L v) hc
      change L (∑ i, c i • a i) = L 0 at h'
      rw [Fin.sum_univ_three] at h'
      simpa only [map_add,map_smul,map_zero,ha,smul_eq_mul,mul_one,
        show L (a 1) = 0 from v.2,show L (a 2) = 0 from u.2,mul_zero,add_zero] using h'
    have he : c 1 • (v:A) + c 2 • (u:A) = 0 := by
      simpa [Fin.sum_univ_three,h,a] using hc
    have h0 : c 1 • v + c 2 • u = 0 := Subtype.ext he
    have hp := congrArg d.symm h0
    simp only [u,v,map_add,map_smul,map_zero,LinearEquiv.symm_apply_apply] at hp
    have h1 := congrFun hp 1
    have h2 := congrFun hp 0
    intro i
    fin_cases i
    · exact h
    · simpa [Pi.single_apply] using h1
    · simpa [Pi.single_apply] using h2
  have hli : LinearIndependent ℂ a := Fintype.linearIndependent_iff.mpr hn
  let e := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hA,Fintype.card_fin])
  have he : (e : Fin 3 → A) = a := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨e,?_,?_,?_⟩
  · exact congrFun he _
  · exact congrFun he _
  · exact congrFun he _

/-- Decompose every chart displacement in those two literal directions. -/
theorem affine_chart_direction_coordinates
    {A : Type*} [AddCommGroup A] [Module ℂ A] (L : A →ₗ[ℂ] ℂ)
    (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L) (x : Fin 2 → ℂ) :
    (d x : A) = x 0 • (d (Pi.single 0 1) : A) + x 1 • (d (Pi.single 1 1) : A) := by
  have h : x = x 0 • (Pi.single 0 1 : Fin 2 → ℂ) + x 1 • (Pi.single 1 1 : Fin 2 → ℂ) := by
    funext i
    fin_cases i <;> simp [Pi.single_apply]
  have he := congrArg (fun x : Fin 2 → ℂ => (d x : A)) h
  simpa only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul] using he

#print axioms affine_chart_has_basis_at_each_point
#print axioms affine_chart_direction_coordinates
end PPTRank
