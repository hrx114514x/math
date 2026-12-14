import Suite.RankV10LinearBinaryPencilBasis
import Suite.RankV10NormalCurveIncidence
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace PPTRank
open scoped Matrix Polynomial BigOperators InnerProductSpace
set_option maxHeartbeats 4100000
/-- The literal normal curve of an everywhere-injective k×(k+1) binary
pencil is represented by an actual basis of Riesz normal vectors. -/
theorem actual_injective_binary_pencil_normal_curve_basis
    {B E : Type*} [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {k : ℕ} (b : Basis (Fin k) ℂ B) (e : OrthonormalBasis (Fin (k+1)) ℂ E)
    (U V : B →ₗ[ℂ] E)
    (hFinite : ∀ t : ℂ, Function.Injective (U+t • V)) (hInfinity : Function.Injective V) :
    ∃ w : Basis (Fin (k+1)) ℂ E, ∀ t : ℂ,
      (LinearMap.range (U+t • V))ᗮ=Submodule.span ℂ ({normalCurve (fun i => w i) (star t)}:Set E) := by
  classical
  let M := LinearMap.toMatrix b e.toBasis U
  let N := LinearMap.toMatrix b e.toBasis V
  let A := affinePolynomialPencil M N
  let f := signedTallMaximalMinors A
  have hInd : LinearIndependent ℂ (fun i j : Fin (k+1) => (f j).coeff i) :=
    injective_linear_binary_pencil_has_cofactor_basis b e.toBasis U V hFinite hInfinity
  let coeff (i j : Fin (k+1)) : ℂ := star ((f j).coeff i)
  have hCoeff : LinearIndependent ℂ coeff := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h
    have H : ∑ i : Fin (k+1), star (a i) • (fun j : Fin (k+1) => (f j).coeff i)=0 := by
      funext j
      have G := congrArg (starRingEnd ℂ) (congrFun h j)
      simpa [coeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul] using G
    intro i
    have h := (Fintype.linearIndependent_iff.mp hInd) _ H i
    exact (map_eq_zero (starRingEnd ℂ)).mp h
  let w₀ (i : Fin (k+1)) : E := e.toBasis.equivFun.symm (coeff i)
  have hW₀ : LinearIndependent ℂ w₀ := hCoeff.map' _ (LinearMap.ker_eq_bot.mpr e.toBasis.equivFun.symm.injective)
  let w := basisOfLinearIndependentOfCardEqFinrank hW₀
    (by rw [←Module.finrank_eq_card_basis e.toBasis])
  have hw : ⇑w=w₀ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hFdeg (j : Fin (k+1)) : (f j).natDegree≤k := by
    dsimp only [f,signedTallMaximalMinors]
    apply Polynomial.natDegree_mul_le.trans
    simp only [Polynomial.natDegree_pow,Polynomial.natDegree_neg,Polynomial.natDegree_one,mul_zero,zero_add]
    rw [Matrix.det_apply']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro p _
    have hsign : (↑(↑(Equiv.Perm.sign p) : ℤ) : ℂ[X]).natDegree = 0 := by
      rw [show (↑(↑(Equiv.Perm.sign p) : ℤ) : ℂ[X]) =
        Polynomial.C (↑(↑(Equiv.Perm.sign p) : ℤ) : ℂ) by simp,Polynomial.natDegree_C]
    apply Polynomial.natDegree_mul_le.trans
    rw [hsign,zero_add]
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ i : Fin k, 1 := by
        apply Finset.sum_le_sum
        intro i _
        change (Polynomial.C (M (j.succAbove (p i)) i)+
          Polynomial.X*Polynomial.C (N (j.succAbove (p i)) i)).natDegree≤1
        exact (Polynomial.natDegree_add_le _ _).trans (max_le_iff.mpr ⟨by simp,
          Polynomial.natDegree_mul_le.trans (by simp)⟩)
      _ = k := by simp
  have hEval (j : Fin (k+1)) (t : ℂ) :
      (∑ i : Fin (k+1), t^(i:ℕ)*(f j).coeff i)=(f j).eval t := by
    calc
      _ = ∑ i : Fin (k+1),(f j).coeff i*t^(i:ℕ) :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (f j).coeff i*t^i) (k+1),Polynomial.eval_eq_sum_range]
        symm
        apply Finset.sum_subset
        · intro n hn
          simp at hn ⊢
          have H := hFdeg j
          omega
        · intro n _ hn
          simp at hn
          exact mul_eq_zero.mpr (Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)))
  refine ⟨w,fun t => ?_⟩
  let r := normalCurve (fun i => w i) (star t)
  have hr0 : r≠0 := actual_normal_curve_nonzero _ w.linearIndependent _
  have hInner (j : Fin (k+1)) : ⟪r,e j⟫_ℂ=(f j).eval t := by
    have H := e.repr_apply_apply r j
    have G : e.repr r j=star ((f j).eval t) := by
      change e.toBasis.coord j r=_
      have hwi (i : Fin (k+1)) : e.toBasis.coord j (w i)=star ((f j).coeff i) := by
        rw [show w i=w₀ i from congrFun hw i]
        change e.toBasis.equivFun (e.toBasis.equivFun.symm (coeff i)) j=_
        rw [LinearEquiv.apply_symm_apply]
      simp only [r,normalCurve,map_sum,map_smul,smul_eq_mul,hwi]
      change (∑ i : Fin (k+1), (starRingEnd ℂ t)^(i:ℕ) * starRingEnd ℂ ((f j).coeff i))=_
      calc
        _ = ∑ i : Fin (k+1), starRingEnd ℂ (t^(i:ℕ) * (f j).coeff i) :=
          Finset.sum_congr rfl (fun _ _ => by rw [map_mul,map_pow])
        _ = _ := by rw [←map_sum,hEval]; rfl
    rw [←inner_conj_symm,←H,G,starRingEnd_apply,star_star]
  have hk (j : Fin k) : ⟪r,(U+t • V) (b j)⟫_ℂ=0 := by
    have H := congrArg (fun c : Fin k → ℂ[X] => (c j).eval t) (signed_tall_maximal_minors_kernel A)
    change ((Aᵀ *ᵥ f) j).eval t=(0:ℂ[X]).eval t at H
    simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,Polynomial.eval_finset_sum,
      Polynomial.eval_mul,Polynomial.eval_zero] at H
    rw [←e.sum_repr ((U+t • V) (b j))]
    simp only [inner_sum,inner_smul_right,hInner]
    convert H using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [A,affinePolynomialPencil]
    simp [M,N,LinearMap.toMatrix_apply,e.coe_toBasis_repr_apply,map_add,map_smul,smul_eq_mul,
      mul_comm t (e.repr (V (b j)) i)]
  have hRange : r ∈ (LinearMap.range (U+t • V))ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    rintro _ ⟨x,rfl⟩
    let Z : B →ₗ[ℂ] ℂ := (innerSL ℂ r).toLinearMap.comp (U+t • V)
    have H : Z=0 := b.ext (fun j => hk j)
    exact DFunLike.congr_fun H x
  have hL : Submodule.span ℂ {r}≤(LinearMap.range (U+t • V))ᗮ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hRange
  have hr : Module.finrank ℂ (LinearMap.range (U+t • V))=k := by
    rw [←(LinearEquiv.ofInjective (U+t • V) (hFinite t)).finrank_eq,Module.finrank_eq_card_basis b,Fintype.card_fin]
  have hR := (LinearMap.range (U+t • V)).finrank_add_finrank_orthogonal
  rw [Module.finrank_eq_card_basis e.toBasis,Fintype.card_fin,hr] at hR
  have hS := finrank_span_singleton (K:=ℂ) hr0
  exact (Submodule.eq_of_le_of_finrank_eq hL (by omega)).symm
#print axioms actual_injective_binary_pencil_normal_curve_basis
end PPTRank

