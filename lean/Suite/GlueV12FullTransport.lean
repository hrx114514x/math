import Suite.GlueV12MarginalQ
import Suite.GlueV11Place

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section helper
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

theorem kronecker_adjoint (A : Matrix J J ℂ) (B : Matrix K K ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,star_mul']

noncomputable def tensorByL (a : J → ℂ) : (K → ℂ) →ₗ[ℂ] (J × K → ℂ) where
  toFun := tensorVec a
  map_add' b c := by ext i; simp [tensorVec,mul_add]
  map_smul' c b := by ext i; simp [tensorVec,smul_eq_mul]; ring

noncomputable def tensorByR (b : K → ℂ) : (J → ℂ) →ₗ[ℂ] (J × K → ℂ) where
  toFun := fun a => tensorVec a b
  map_add' u v := by ext i; simp [tensorVec,add_mul]
  map_smul' c a := by ext i; simp [tensorVec,smul_eq_mul,mul_assoc]

theorem linear_kills_std_basis {D : Type} [AddCommMonoid D] [Module ℂ D]
    (F : (J → ℂ) →ₗ[ℂ] D) (h : ∀ j : J, F (Pi.single j 1) = 0) : F = 0 := by
  apply LinearMap.pi_ext
  intro i x
  have hh : (Pi.single i x : J → ℂ) = x • (Pi.single i (1:ℂ) : J → ℂ) := by
    ext j
    by_cases h : j=i
    · subst j; simp
    · simp [Pi.single_apply,h,Ne.symm h,smul_eq_mul]
  rw [hh,map_smul,h,smul_zero,LinearMap.zero_apply]

theorem congr_kernel_source {X : Matrix (J × K) (J × K) ℂ} (hX : X.PosSemidef)
    (A : Matrix J J ℂ) (B : Matrix K K ℂ) {z : J × K → ℂ}
    (h : localCongr A B X *ᵥ z = 0) : X *ᵥ ((Aᴴ ⊗ₖ Bᴴ) *ᵥ z) = 0 := by
  have hq : form (localCongr A B X) z z = 0 := by rw [form,h,dotProduct_zero]
  change form ((A ⊗ₖ B)*X*(A ⊗ₖ B)ᴴ) z z = 0 at hq
  have ee := pullback_form X ((A ⊗ₖ B)ᴴ) z
  rw [Matrix.conjTranspose_conjTranspose] at ee
  rw [ee,kronecker_adjoint] at hq
  exact (hX.dotProduct_mulVec_zero_iff _).mp hq

theorem kernel_cancel_adjoint {C Ci : Matrix J J ℂ} (h : C*Ci=1) {z : J → ℂ}
    (he : Cᴴ *ᵥ z = 0) : z = 0 := by
  have e := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] at e
  have hh := congrArg (fun u => Ciᴴ *ᵥ u) he
  change Ciᴴ *ᵥ (Cᴴ *ᵥ z) = Ciᴴ *ᵥ 0 at hh
  rwa [Matrix.mulVec_mulVec,e,Matrix.one_mulVec,Matrix.mulVec_zero] at hh

/-- Invertible complex local coordinate changes preserve full local rank
on the first party, even though weighted partial traces need not be
plain congruences when the second local map is nonunitary. -/
theorem localCongr_full_marginalL {X : Matrix (J × K) (J × K) ℂ}
    (hX : X.PosSemidef) (hL : (marginalL X).PosDef)
    (A Ai : Matrix J J ℂ) (B Bi : Matrix K K ℂ)
    (hA : A*Ai=1) (hB : Bi*B=1) :
    (marginalL (localCongr A B X)).PosDef := by
  have hY := localCongr_psd A B hX
  apply psd_posDef_of_no_kernel (marginalL_psd hY)
  intro a ha
  have each := (marginalL_kernel_iff hY a).mp ha
  have hkill (b : K) : X *ᵥ tensorVec (Aᴴ *ᵥ a) (Bᴴ *ᵥ Pi.single b 1) = 0 := by
    have h := congr_kernel_source hX A B (each b)
    have e : leftSlice b *ᵥ a = tensorVec a (Pi.single b 1) := funext (leftSlice_product a b)
    rwa [e,kron_on_product] at h
  let F := X.mulVecLin.comp (tensorByL (Aᴴ *ᵥ a))
  have eF : F.comp (Bᴴ).mulVecLin = 0 := linear_kills_std_basis _ hkill
  have sB := congrArg Matrix.conjTranspose hB
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] at sB
  have killAll (v : K → ℂ) : F v = 0 := by
    have x := LinearMap.congr_fun eF (Biᴴ *ᵥ v)
    change F (Bᴴ *ᵥ (Biᴴ *ᵥ v)) = 0 at x
    rwa [Matrix.mulVec_mulVec,sB,Matrix.one_mulVec] at x
  have hkernel : marginalL X *ᵥ (Aᴴ *ᵥ a) = 0 := by
    apply (marginalL_kernel_iff hX _).mpr
    intro b
    have e : leftSlice b *ᵥ (Aᴴ *ᵥ a) = tensorVec (Aᴴ *ᵥ a) (Pi.single b 1) :=
      funext (leftSlice_product _ b)
    rw [e]
    exact killAll (Pi.single b 1)
  have hzero : Aᴴ *ᵥ a = 0 := by
    by_contra! hn
    have h := hL.2 _ hn
    rw [hkernel,dotProduct_zero] at h
    exact lt_irrefl _ h
  exact kernel_cancel_adjoint hA hzero

theorem localCongr_full_marginalR {X : Matrix (J × K) (J × K) ℂ}
    (hX : X.PosSemidef) (hR : (marginalR X).PosDef)
    (A Ai : Matrix J J ℂ) (B Bi : Matrix K K ℂ)
    (hA : Ai*A=1) (hB : B*Bi=1) :
    (marginalR (localCongr A B X)).PosDef := by
  have hY := localCongr_psd A B hX
  apply psd_posDef_of_no_kernel (marginalR_psd hY)
  intro b hb
  have each := (marginalR_kernel_iff hY b).mp hb
  have hkill (a : J) : X *ᵥ tensorVec (Aᴴ *ᵥ Pi.single a 1) (Bᴴ *ᵥ b) = 0 := by
    have h := congr_kernel_source hX A B (each a)
    have e : rightSlice a *ᵥ b = tensorVec (Pi.single a 1) b := funext (rightSlice_product b a)
    rwa [e,kron_on_product] at h
  let F := X.mulVecLin.comp (tensorByR (Bᴴ *ᵥ b))
  have eF : F.comp (Aᴴ).mulVecLin = 0 := linear_kills_std_basis _ hkill
  have sA := congrArg Matrix.conjTranspose hA
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] at sA
  have killAll (v : J → ℂ) : F v = 0 := by
    have x := LinearMap.congr_fun eF (Aiᴴ *ᵥ v)
    change F (Aᴴ *ᵥ (Aiᴴ *ᵥ v)) = 0 at x
    rwa [Matrix.mulVec_mulVec,sA,Matrix.one_mulVec] at x
  have hkernel : marginalR X *ᵥ (Bᴴ *ᵥ b) = 0 := by
    apply (marginalR_kernel_iff hX _).mpr
    intro a
    have e : rightSlice a *ᵥ (Bᴴ *ᵥ b) = tensorVec (Pi.single a 1) (Bᴴ *ᵥ b) :=
      funext (rightSlice_product _ a)
    rw [e]
    exact killAll (Pi.single a 1)
  have hzero : Bᴴ *ᵥ b = 0 := by
    by_contra! hn
    have h := hR.2 _ hn
    rw [hkernel,dotProduct_zero] at h
    exact lt_irrefl _ h
  exact kernel_cancel_adjoint hB hzero

#print axioms localCongr_full_marginalL
#print axioms localCongr_full_marginalR
end helper
end LeanSuite.GlueV10
