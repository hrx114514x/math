import Suite.RankV10SaturatedFinitePencilOrders
import Suite.RankV10ActualPencilLineBudget
namespace PPTRank
open scoped Matrix BigOperators Polynomial Classical
set_option maxHeartbeats 4800000
private theorem saturated_restrict_pencil_affine_line_is_univariate
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) (u v : Fin 2 → ℂ) :
    (affineCoordinatePencil b f T U V).map (restrictAffineLinePolynomial u v) =
      affinePolynomialPencil (LinearMap.toMatrix b f (T+u 0 • U+u 1 • V))
        (LinearMap.toMatrix b f (v 0 • U+v 1 • V)) := by
  apply Matrix.ext
  intro i j
  simp only [affineCoordinatePencil,affinePolynomialPencil,Matrix.of_apply,Matrix.map_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,restrictAffineLinePolynomial,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',LinearMap.toMatrix_apply,LinearMap.add_apply,
    LinearMap.smul_apply,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
  ring
theorem actual_saturated_affine_pencil_has_common_functional
    {B E J : Type*} [Fintype J]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (U V : B→ₗ[ℂ] E) (hU : Function.Injective U)
    (t : J→ℂ) (ht : Function.Injective t)
    (mass : (∑ j,Module.finrank ℂ (LinearMap.ker (U+t j • V)))=Module.finrank ℂ B) :
    ∃ f : E→ₗ[ℂ] ℂ, f≠0 ∧ f.comp U=0 ∧ f.comp V=0 := by
  classical
  let n := Module.finrank ℂ B
  let b := Module.finBasis ℂ B
  let e := Module.finBasisOfFinrankEq ℂ E hE
  let A := affineCoordinatePencil b e U V 0
  let u : Fin 2→ℂ := ![0,0]
  let v : Fin 2→ℂ := ![1,0]
  let W := LinearMap.toMatrix b e U
  let Z := LinearMap.toMatrix b e V
  have hRest : A.map (restrictAffineLinePolynomial u v)=affinePolynomialPencil W Z := by
    rw [saturated_restrict_pencil_affine_line_is_univariate]
    simp [u,v,W,Z]
  obtain ⟨i,hi⟩ := injective_tall_matrix_has_actual_nonzero_maximal_minor _
    (matrix_of_injective_map_injective_mulVec b e U hU)
  have hn : ∃ i : Fin (n+1), ((affinePolynomialPencil W Z).submatrix i.succAbove id).det≠0 := by
    refine ⟨i,?_⟩
    intro H
    have R := congrArg (Polynomial.eval 0) H
    rw [Polynomial.eval_zero] at R
    change Polynomial.evalRingHom 0 ((affinePolynomialPencil W Z).submatrix i.succAbove id).det=0 at R
    rw [RingHom.map_det] at R
    have heq : ((affinePolynomialPencil W Z).submatrix i.succAbove id).map (Polynomial.evalRingHom 0)=W.submatrix i.succAbove id := by
      ext
      simp [affinePolynomialPencil]
    exact hi (heq ▸ R)
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (U+t j • V))
  have horder (j : J) (i : Fin (n+1)) : (Polynomial.X-Polynomial.C (t j))^(k j)∣
      ((affinePolynomialPencil W Z).submatrix i.succAbove id).det := by
    let D := (A.submatrix i.succAbove id).det
    have hm : D∈signedMaximalMinorIdeal A := by
      have H : (-1 : MvPolynomial (Fin 2) ℂ)^(i:ℕ)*D∈signedMaximalMinorIdeal A :=
        Ideal.subset_span ⟨i,rfl⟩
      have hh := (signedMaximalMinorIdeal A).mul_mem_left ((-1 : MvPolynomial (Fin 2) ℂ)^(i:ℕ)) H
      rwa [←mul_assoc,←pow_add,←two_mul,pow_mul,neg_one_sq,one_pow,one_mul] at hh
    have H := maximal_minor_ideal_le_affine_point_power_of_kernel A (u+t j • v) hm
    have hK : Module.finrank ℂ (LinearMap.ker ((A.map (MvPolynomial.eval (u+t j • v))).mulVecLin))=k j := by
      change Module.finrank ℂ (LinearMap.ker (((affineCoordinatePencil b e U V 0).map
        (MvPolynomial.eval (u+t j • v))).mulVecLin))=k j
      rw [affine_coordinate_pencil_evaluates_to_slice,←actual_slice_nullity_eq_matrix_nullity]
      have c0 : (u+t j • v) 0=t j := by change (0:ℂ)+t j*1=t j; ring
      have c1 : (u+t j • v) 1=0 := by change (0:ℂ)+t j*0=0; ring
      rw [c0,c1,zero_smul,add_zero]
    rw [hK] at H
    have Q := point_power_restrict_has_line_root_factor u v (t j) (k j) D H
    change _∣(restrictAffineLinePolynomial u v) ((A.submatrix i.succAbove id).det) at Q
    rw [RingHom.map_det] at Q
    change _∣((A.map (restrictAffineLinePolynomial u v)).submatrix i.succAbove id).det at Q
    rwa [hRest] at Q
  obtain ⟨a,ha,hW,hZ⟩ := saturated_finite_pencil_orders_force_fixed_annihilator W Z t ht k mass horder hn
  let f : E→ₗ[ℂ] ℂ := ∑ i,a i • e.coord i
  have hf (y : E) : f y=∑ i,a i*e.repr y i := by simp [f,Basis.coord_apply,smul_eq_mul]
  have hN : f≠0 := by
    intro H
    apply ha
    funext i
    have Q := congrArg (fun m : E→ₗ[ℂ] ℂ => m (e i)) H
    change f (e i)=0 at Q
    rw [hf] at Q
    simpa [Basis.repr_self,Finsupp.single_apply,Finset.sum_ite_eq',eq_comm] using Q
  refine ⟨f,hN,b.ext (fun j => ?_),b.ext (fun j => ?_)⟩
  · have H := congrFun hW j
    change f (U (b j))=0
    rw [hf]
    simpa [W,Matrix.mulVec,dotProduct,LinearMap.toMatrix_apply,mul_comm] using H
  · have H := congrFun hZ j
    change f (V (b j))=0
    rw [hf]
    simpa [Z,Matrix.mulVec,dotProduct,LinearMap.toMatrix_apply,mul_comm] using H
#print axioms actual_saturated_affine_pencil_has_common_functional
end PPTRank
