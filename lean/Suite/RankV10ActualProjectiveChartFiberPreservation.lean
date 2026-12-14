import Suite.RankV10CommonAffineGraphCoordinateSystem
import Suite.RankV10ActualHomogeneousChart
import Suite.RankV10ActualAffinePencilZeroLocus
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace Classical
set_option maxHeartbeats 3100000
/-- Scaling a literal labelled point into its chart changes neither its
pencil nullity nor its actual output normal subspace. -/
theorem actual_projective_graph_chart_preserves_fibers
    {A B F : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (d : Basis (Fin 3) ℂ A) (L : A →ₗ[ℂ] ℂ) (hL : L=d.coord 0)
    (e : Basis (Fin n) ℂ B) (f : Basis (Fin (n+1)) ℂ F)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (a b : ℂ)
    (x : A) (hx : L x≠0) (hLine : d.repr x 2=a*(L x)+b*(d.repr x 1)) :
    let t := (L x)⁻¹*d.repr x 1
    let z : Fin 2 → ℂ := ![0,a]+t • ![1,b]
    let W := C (d 0)+z 0 • C (d 1)+z 1 • C (d 2)
    ((L x)⁻¹ • x = d 0+z 0 • d 1+z 1 • d 2) ∧
    (LinearMap.range W)ᗮ = (LinearMap.range (C x))ᗮ ∧
    Module.finrank ℂ (LinearMap.ker
      ((affineCoordinatePencil e f (C (d 0)) (C (d 1)) (C (d 2))).map
        (MvPolynomial.eval z)).mulVecLin) = Module.finrank ℂ (LinearMap.ker (C x)) := by
  classical
  dsimp only
  let t := (L x)⁻¹*d.repr x 1
  let z : Fin 2 → ℂ := ![0,a]+t • ![1,b]
  have h₀ : L x = d.repr x 0 := by rw [hL,Basis.coord_apply]
  have h₀' : (L x)⁻¹*d.repr x 0=1 := by rw [←h₀,inv_mul_cancel₀ hx]
  have h₁ : z 0 = (L x)⁻¹*d.repr x 1 := by simp [z,t]
  have h₂ : z 1 = (L x)⁻¹*d.repr x 2 := by
    simp only [z,t,Pi.add_apply,Pi.smul_apply,Matrix.cons_val_one,Matrix.cons_val_zero,smul_eq_mul]
    rw [hLine]
    calc
      a + (L x)⁻¹*(d.repr x) 1*b =
        (L x)⁻¹*L x*a + (L x)⁻¹*(d.repr x) 1*b := by rw [inv_mul_cancel₀ hx,one_mul]
      _ = (L x)⁻¹*(a*L x+b*(d.repr x) 1) := by ring
  have hX : (L x)⁻¹ • x = d 0+z 0 • d 1+z 1 • d 2 := by
    have H := congrArg (fun w : A => (L x)⁻¹ • w) (d.sum_repr x)
    simpa only [Fin.sum_univ_three,smul_add,smul_smul,h₀',one_smul,←h₁,←h₂] using H.symm
  have hW : C (d 0)+z 0 • C (d 1)+z 1 • C (d 2)=(L x)⁻¹ • C x := by
    have H := congrArg C hX
    simpa only [map_add,map_smul] using H.symm
  change _ ∧ (LinearMap.range (C (d 0)+z 0 • C (d 1)+z 1 • C (d 2)))ᗮ=_ ∧ _
  refine ⟨hX,?_,?_⟩
  · rw [hW,LinearMap.range_smul _ _ (inv_ne_zero hx)]
  · change Module.finrank ℂ (LinearMap.ker
      ((affineCoordinatePencil e f (C (d 0)) (C (d 1)) (C (d 2))).map
        (MvPolynomial.eval z)).mulVecLin)=_
    rw [affine_coordinate_pencil_evaluates_to_slice,←actual_slice_nullity_eq_matrix_nullity,
      hW,LinearMap.ker_smul _ _ (inv_ne_zero hx)]
#print axioms actual_projective_graph_chart_preserves_fibers
end PPTRank
