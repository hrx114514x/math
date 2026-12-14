import Suite.PPTV24SiteResetEntropy
import Suite.PPTV24SpectralEntropyFiniteMixture
import Suite.PPTV24BernoulliEntropyAverage
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL marginalL_add)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
 [Fintype R] [DecidableEq R]
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

def siteResetMixture (u : ℝ) (X : H) : H :=
  ∑ x : I→Bool,(retainProb u x:ℂ)•siteResetMask (retained x Finset.univ) X

theorem siteResetMixture_psd (u : ℝ) (u0 : 0≤u) (u1 : u≤1) (X : H)
    (p : X.PosSemidef) : (siteResetMixture u X).PosSemidef := by
  unfold siteResetMixture
  apply Finset.sum_induction _ (fun Y : H=>Y.PosSemidef)
  · intro a b ha hb
    exact ha.add hb
  · exact Matrix.PosSemidef.zero
  · intro x _
    exact LeanSuite.GlueV10.real_smul_psd _ (retainProb_nonneg u u0 u1 x) (siteResetMask_psd _ X p)

theorem siteResetMixture_reference (u : ℝ) (X : H) :
    marginalL (siteResetMixture u X)=marginalL X := by
  ext r s
  have t := congrArg Complex.ofReal (retainProb_total (I:=I) u)
  rw [Complex.ofReal_sum, Complex.ofReal_one] at t
  simp only [siteResetMixture,marginalL,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  change (∑ x : I→Bool,(retainProb u x:ℂ)*marginalL (siteResetMask (retained x Finset.univ) X) r s)=_
  simp_rw [siteResetMask_reference]
  rw [←Finset.sum_mul,t,one_mul]
  rfl

theorem siteResetMixture_entropy_bound (u : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (X : H) (p : X.PosSemidef) (t : X.trace.re=1) :
    referenceEntropyDeficit (siteResetMixture u X) (siteResetMixture_psd u u0 u1 X p) ≤
      ∑ x : I→Bool,retainProb u x*referenceEntropyDeficit
        (siteSubsetMatrix (retained x Finset.univ) X) (siteSubsetMatrix_psd _ X p) := by
  let Mask (x : I→Bool) := siteResetMask (retained x Finset.univ) X
  let mp (x : I→Bool) := siteResetMask_psd (retained x Finset.univ) X p
  have j := spectral_entropy_finite_mixture Finset.univ Mask (retainProb u) mp
    (fun x _=>retainProb_nonneg u u0 u1 x) (retainProb_total u)
      (siteResetMixture u X) rfl (siteResetMixture_psd u u0 u1 X p)
  simp_rw [←siteResetMask_deficit _ X p t]
  unfold referenceEntropyDeficit
  rw [vonNeumannSpectral_congr _ _ (siteResetMixture_reference u X)]
  have re (x : I→Bool) :
      vonNeumannSpectral _ (spectral_ref_marginal_psd (Mask x) (mp x)).1 =
        vonNeumannSpectral _ (spectral_ref_marginal_psd X p).1 :=
    vonNeumannSpectral_congr _ _ (siteResetMask_reference _ X) _ _
  dsimp only [Mask,mp] at re j
  simp_rw [re,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,retainProb_total,one_mul]
  exact sub_le_sub_left j _

#print axioms siteResetMixture_entropy_bound
end
end LeanSuite.PPTSlot
