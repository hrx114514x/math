import Suite.PPTV24SiteSubsetMarginals
import Suite.PPTV24StrictStrongSubadditivity
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL marginalL_psd)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
 [Fintype R] [DecidableEq R]
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

theorem siteSubset_reference (S : Finset I) (X : H) :
    marginalL (siteSubsetMatrix S X)=marginalL X := by
  ext r s
  simp only [marginalL,siteSubsetMatrix,Matrix.submatrix_apply]
  let e := siteSplit (A:=A) S
  let F := fun f : I→A => X (r,f) (s,f)
  change (∑ a,∑ b,F (e.symm (a,b)))=∑ a,F a
  exact (Fintype.sum_prod_type (fun v=>F (e.symm v))).symm.trans (Equiv.sum_comp e.symm F)

theorem siteResetMask_reference (S : Finset I) (X : H) :
    marginalL (siteResetMask S X)=marginalL X := by
  ext r s
  let e := siteSplit (A:=A) S
  let J := {i // i∉S}→A
  let d : ℝ := Fintype.card J
  have d0 : d≠0 := by dsimp [d]; exact_mod_cast (Fintype.card_ne_zero : Fintype.card J ≠0)
  have re := (Equiv.sum_comp e.symm
    (fun f=>(siteResetMask S X) (r,f) (s,f))).symm
  change ∑ f,(siteResetMask S X) (r,f) (s,f)=_
  rw [re,Fintype.sum_prod_type]
  have z (f : {i // i∈S}→A) (g : J) :
      siteResetMask S X (r,e.symm (f,g)) (s,e.symm (f,g))=
        ((d⁻¹:ℝ):ℂ)*siteSubsetMatrix S X (r,f) (s,f) := by
    have h (i : R) : siteReferenceSplit S (i,e.symm (f,g))=((i,f),g) := by
      simp [siteReferenceSplit,e]
    unfold siteResetMask
    simp only [Matrix.submatrix_apply,h, Matrix.kronecker_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one]
    exact mul_comm _ _
  simp only [z,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcancel (y : ℂ) : (Fintype.card J:ℂ)*(((d⁻¹:ℝ):ℂ)*y)=y := by
    rw [← Complex.ofReal_natCast,←mul_assoc,←Complex.ofReal_mul]
    change ((d*d⁻¹:ℝ):ℂ)*y=y
    rw [mul_inv_cancel₀ d0,Complex.ofReal_one,one_mul]
  conv_lhs =>
    arg 2
    intro f
    exact hcancel _
  exact congrArg (fun Y : Matrix R R ℂ=>Y r s) (siteSubset_reference S X)

theorem siteResetMask_entropy (S : Finset I) (X : H) (p : X.PosSemidef)
    (t : X.trace.re=1) :
    vonNeumannSpectral (siteResetMask S X) (siteResetMask_psd S X p).1=
    vonNeumannSpectral (siteSubsetMatrix S X) (siteSubsetMatrix_psd S X p).1+
      Real.log (Fintype.card ({i // i∉S}→A)) := by
  let Y := siteSubsetMatrix S X
  let J := {i // i∉S}→A
  let P := Y⊗ₖ((((Fintype.card J:ℝ)⁻¹:ℝ):ℂ)•(1:Matrix J J ℂ))
  have hp : P.PosSemidef := kronecker_psd_explicit _ _ (siteSubsetMatrix_psd S X p)
    (LeanSuite.GlueV10.real_smul_psd _ (by positivity) Matrix.PosSemidef.one)
  have hY : Y.trace.re=1 := by
    dsimp [Y]
    rw [siteSubsetMatrix_trace,t]
  exact (entropySquareReindex_entropy (siteReferenceSplit S).symm P hp.1 (siteResetMask_psd S X p).1).trans
    (spectral_entropy_uniform_product Y (siteSubsetMatrix_psd S X p) hY hp)

theorem siteResetMask_deficit (S : Finset I) (X : H) (p : X.PosSemidef)
    (t : X.trace.re=1) :
    referenceEntropyDeficit (siteResetMask S X) (siteResetMask_psd S X p)=
      referenceEntropyDeficit (siteSubsetMatrix S X) (siteSubsetMatrix_psd S X p) := by
  let J := {i // i∉S}→A
  let K := {i // i∈S}→A
  have cc : (Fintype.card (I→A):ℝ)= (Fintype.card K:ℝ)*(Fintype.card J:ℝ) := by
    exact_mod_cast ((Fintype.card_congr (siteSplit (A:=A) S)).trans (Fintype.card_prod K J))
  have dJ : (Fintype.card J : ℝ)≠0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card J≠0)
  have dK : (Fintype.card K : ℝ)≠0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card K≠0)
  have rr : marginalL (siteResetMask S X)=marginalL (siteSubsetMatrix S X) :=
    (siteResetMask_reference S X).trans (siteSubset_reference S X).symm
  unfold referenceEntropyDeficit
  rw [siteResetMask_entropy S X p t,cc,Real.log_mul dK dJ,
    vonNeumannSpectral_congr _ _ rr]
  ring

#print axioms siteResetMask_deficit
end
end LeanSuite.PPTSlot
