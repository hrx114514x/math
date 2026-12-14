import Suite.RankV10ActualHomogeneousChart
import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 2700000
/-- Integrate the actual chart row on both original spaces. Because the
two factors are linear maps on the original spaces, no basis-invariance
assumption is needed when changing the first affine chart. -/
theorem separated_chart_row_has_original_linear_factors
    {A B F : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (e₀ : Basis (Fin 3) ℂ A) (e : Basis (Fin n) ℂ B)
    (f : OrthonormalBasis (Fin (n+1)) ℂ F)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (i : Fin (n+1)) (a b : ℂ) (c : Fin n → ℂ)
    (H : ∀ (z : Option (Fin 2) → ℂ) (j : Fin n),
      LinearMap.toMatrix e f.toBasis
        (z none • C (e₀ 0)+z (some 0) • C (e₀ 1)+z (some 1) • C (e₀ 2)) i j =
        (z (some 1)-(a*z none+b*z (some 0)))*c j) :
    ∃ l : A →ₗ[ℂ] ℂ, ∃ r : B →ₗ[ℂ] ℂ,
      ∀ x y, ⟪f i,C x y⟫_ℂ=l x*r y := by
  classical
  let l : A →ₗ[ℂ] ℂ := e₀.coord 2-a • e₀.coord 0-b • e₀.coord 1
  let r := e.constr ℂ c
  refine ⟨l,r,fun x y => ?_⟩
  let z : Option (Fin 2) → ℂ := Option.elim' (e₀.repr x 0) ![e₀.repr x 1,e₀.repr x 2]
  have hx : z none • C (e₀ 0) + z (some 0) • C (e₀ 1) + z (some 1) • C (e₀ 2)=C x := by
    have G := congrArg C (e₀.sum_repr x)
    simpa [z,Fin.sum_univ_three,map_add,map_smul,add_assoc] using G
  have h (j : Fin n) : ⟪f i,C x (e j)⟫_ℂ=l x*(r (e j)) := by
    have G := H z j
    rw [hx,LinearMap.toMatrix_apply,f.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply] at G
    rw [show r (e j)=c j from Basis.constr_basis _ _ _ j]
    rw [G]
    congr 1
    simp [l,z,Basis.coord_apply,smul_eq_mul]
    ring
  let Q : B →ₗ[ℂ] ℂ := (innerSL ℂ (f i)).toLinearMap.comp (C x)
  have hr : Q=(l x) • r := e.ext h
  exact DFunLike.congr_fun hr y
#print axioms separated_chart_row_has_original_linear_factors
end PPTRank
