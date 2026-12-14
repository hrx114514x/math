import Suite.GlueV11Normalize

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
section generic
variable {J : Type} [Fintype J] [DecidableEq J]
local notation "M" => Matrix J J ℂ

theorem square_matrix_factor_left {S Z : M}
    (h : LinearMap.range Z.mulVecLin ≤ LinearMap.range S.mulVecLin) :
    ∃ C : M, Z = S*C := by
  classical
  have g (j : J) : ∃ a : J → ℂ, S *ᵥ a = fun i => Z i j := by
    have hZ : (fun i => Z i j) ∈ LinearMap.range Z.mulVecLin :=
      ⟨Pi.single j 1,Matrix.mulVec_single_one _ _⟩
    exact h hZ
  choose v hv using g
  refine ⟨fun i j => v j i,?_⟩
  ext i j
  exact (congrFun (hv j) i).symm

/-- A Hermitian matrix supported in the range of a Hermitian S is SCS
for some Hermitian C, with no nonsingularity assumption on S. -/
theorem hermitian_factor_both {S Z : M} (hS : S.IsHermitian) (hZ : Z.IsHermitian)
    (h : LinearMap.range Z.mulVecLin ≤ LinearMap.range S.mulVecLin) :
    ∃ C : M, C.IsHermitian ∧ Z = S*C*S := by
  classical
  let U := LinearMap.range S.mulVecLin
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let P : M := LinearMap.toMatrix' (U.subtype.comp g)
  have hp : P.mulVecLin = U.subtype.comp g := Matrix.toLin'_toMatrix' _
  have range_le : LinearMap.range P.mulVecLin ≤ LinearMap.range S.mulVecLin := by
    intro v hv
    rcases hv with ⟨w,rfl⟩
    rw [hp]
    exact (g w).prop
  obtain ⟨G,hG⟩ := square_matrix_factor_left range_le
  have hPZ : P*Z = Z := by
    apply (LinearMap.toMatrix' : ((J → ℂ) →ₗ[ℂ] J → ℂ) ≃ₗ[ℂ] M).symm.injective
    change (P*Z).mulVecLin = Z.mulVecLin
    apply LinearMap.ext
    intro x
    rw [Matrix.mulVecLin_mul,LinearMap.comp_apply,hp]
    exact congrArg Subtype.val (LinearMap.congr_fun hg
      ⟨Z.mulVecLin x,h ⟨x,rfl⟩⟩)
  have hZ' : Zᴴ = Z := hZ
  have hS' : Sᴴ = S := hS
  have hZP : Z*Pᴴ = Z := by
    simpa only [Matrix.conjTranspose_mul,hZ'] using congrArg Matrix.conjTranspose hPZ
  refine ⟨G*Z*Gᴴ,?_,?_⟩
  · unfold Matrix.IsHermitian
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hZ',Matrix.mul_assoc]
  · have ht : (P*Z)*Pᴴ = Z := by rw [hPZ,hZP]
    rw [hG,Matrix.conjTranspose_mul,hS'] at ht
    simpa only [Matrix.mul_assoc] using ht.symm

theorem identity_psd_perturbation (C : M) (hC : C.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → (1+(t:ℂ)•C).PosSemidef := by
  classical
  let U : M := hC.eigenvectorUnitary
  let eig := hC.eigenvalues
  let d : ℝ := ∑ j, |eig j|
  have d0 : 0 ≤ d := Finset.sum_nonneg fun j _ => abs_nonneg (eig j)
  have dp : 0 < 1+d := by linarith
  let ε := (1+d)⁻¹
  have ep : 0 < ε := inv_pos.mpr dp
  refine ⟨ε,ep,?_⟩
  intro t ht
  have hd (j : J) : |eig j| ≤ d :=
    Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset J)) => abs_nonneg (eig k))
      (Finset.mem_univ j)
  have hl (j : J) : 0 ≤ 1+t*eig j := by
    have habs : |t*eig j| ≤ ε*d := by
      rw [abs_mul]
      exact mul_le_mul ht (hd j) (abs_nonneg _) ep.le
    have hεd : ε*d ≤ 1 := by
      change (1+d)⁻¹*d ≤ 1
      rw [inv_mul_eq_div]
      exact (div_le_one dp).mpr (by linarith)
    have q := neg_abs_le (t*eig j)
    linarith [habs.trans hεd]
  let D : M := Matrix.diagonal (fun j => ((eig j:ℝ):ℂ))
  have hspec : C = U*D*Uᴴ := hC.spectral_theorem
  have hU : U*Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hC.eigenvectorUnitary.2)
  have diag_psd : (1+(t:ℂ)•D).PosSemidef := by
    have e : (1+(t:ℂ)•D : M) = Matrix.diagonal (fun j => ((1+t*eig j:ℝ):ℂ)) := by
      ext j k
      by_cases h : j=k
      · subst k; simp [D,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
      · simp [D,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,h]
    rw [e]
    exact Matrix.PosSemidef.diagonal fun j => by
      change (0:ℂ) ≤ ((1+t*eig j:ℝ):ℂ)
      exact_mod_cast hl j
  have he : 1+(t:ℂ)•C = U*(1+(t:ℂ)•D)*Uᴴ := by
    rw [hspec,Matrix.mul_add,mul_one,Matrix.add_mul,Matrix.mul_smul,smul_mul_assoc,hU]
  rw [he]
  exact diag_psd.mul_mul_conjTranspose_same U

/-- The ordinary support perturbation lemma, proved for singular as well
as invertible PSD matrices over the full complex vector space. -/
theorem psd_small_supported_perturbation {X Z : M}
    (hX : X.PosSemidef) (hZ : Z.IsHermitian)
    (h : LinearMap.range Z.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → (X+(t:ℂ)•Z).PosSemidef := by
  let S := hX.sqrt
  have hS : S.IsHermitian := hX.posSemidef_sqrt.isHermitian
  have hSe : Sᴴ = S := hS
  have hSsq : S*S = X := hX.sqrt_mul_self
  have hR : LinearMap.range Z.mulVecLin ≤ LinearMap.range S.mulVecLin := by
    intro a ha
    have g := h ha
    rw [← hSsq,Matrix.mulVecLin_mul] at g
    obtain ⟨v,hv⟩ := g
    exact ⟨S.mulVecLin v,hv⟩
  obtain ⟨C,hC,he⟩ := hermitian_factor_both hS hZ hR
  obtain ⟨ε,eph,ep⟩ := identity_psd_perturbation C hC
  refine ⟨ε,eph,fun t ht => ?_⟩
  have hD := (ep t ht).mul_mul_conjTranspose_same S
  rw [hSe,Matrix.mul_add,mul_one,Matrix.add_mul,Matrix.mul_smul,smul_mul_assoc,hSsq,← he] at hD
  exact hD

#print axioms psd_small_supported_perturbation
end generic
end LeanSuite.GlueV10
