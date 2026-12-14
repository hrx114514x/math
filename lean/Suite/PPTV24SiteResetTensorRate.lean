import Suite.PPTV24SiteTripartiteMarginals
import Suite.PPTV24SiteResetMixture
import Suite.PPTV24SiteSubsetEndpoints
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL marginalR marginalL_psd marginalR_psd)
noncomputable section
variable {I A R : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
 [Fintype R] [DecidableEq R] [Nonempty R]
local notation "H" => Matrix (R×(I→A)) (R×(I→A)) ℂ

def siteSubsetDeficit (X : H) (p : X.PosSemidef) (S : Finset I) : ℝ :=
  referenceEntropyDeficit (siteSubsetMatrix S X) (siteSubsetMatrix_psd S X p)

theorem siteSubsetDeficit_supermodular (X : H) (p : X.PosSemidef) (S T : Finset I)
    (st : S⊆T) (i : I) (it : i∉T) :
    siteSubsetDeficit X p (insert i S)-siteSubsetDeficit X p S ≤
      siteSubsetDeficit X p (insert i T)-siteSubsetDeficit X p T := by
  have hi : i∉S := fun h=>it (st h)
  let W := siteInsertTriMatrix S T st i it X
  let pW : W.PosSemidef := (siteSubsetMatrix_psd (insert i T) X p).submatrix _
  have h := strong_subadditivity_spectral W pW
  have E0 := entropySquareReindex_entropy (siteInsertTriEquiv S T st i it) _
    (siteSubsetMatrix_psd (insert i T) X p).1 pW.1
  change vonNeumannSpectral W pW.1=_ at E0
  have E1 := vonNeumannSpectral_congr _ _ (siteInsert_tri_middle S T st i it X)
    (marginalL_psd (marginalR_psd (pW.submatrix _))).1 (siteSubsetMatrix_psd S X p).1
  have E2 := (vonNeumannSpectral_congr _ _ (siteInsert_tri_left S T st i it X)
    (marginalL_psd pW).1 ((siteSubsetMatrix_psd (insert i S) X p).submatrix _).1).trans
    (entropySquareReindex_entropy (siteInsertSplit S i hi) _ (siteSubsetMatrix_psd (insert i S) X p).1
      ((siteSubsetMatrix_psd (insert i S) X p).submatrix _).1)
  have E3 := (vonNeumannSpectral_congr _ _ (siteInsert_tri_right S T st i it X)
    (marginalR_psd (pW.submatrix _)).1 ((siteSubsetMatrix_psd T X p).submatrix _).1).trans
    (entropySquareReindex_entropy (siteSubsetNestedRef S T st) _ (siteSubsetMatrix_psd T X p).1
      ((siteSubsetMatrix_psd T X p).submatrix _).1)
  change vonNeumannSpectral (ssaY W) _ = _ at E1
  change vonNeumannSpectral (marginalL W) _ = _ at E2
  change vonNeumannSpectral (ssaYZ W) _ = _ at E3
  rw [E0,E1,E2,E3] at h
  have eqR (U : Finset I) :
      vonNeumannSpectral (marginalL (siteSubsetMatrix U X))
        (spectral_ref_marginal_psd _ (siteSubsetMatrix_psd U X p)).1 =
      vonNeumannSpectral (marginalL X) (spectral_ref_marginal_psd X p).1 :=
    vonNeumannSpectral_congr _ _ (siteSubset_reference U X) _ _
  have eqD (U : Finset I) :
      Real.log (Fintype.card ({j // j∈U}→A)) = U.card*Real.log (Fintype.card A) := by
    simp [Fintype.card_fun,Real.log_pow]
  simp only [siteSubsetDeficit,referenceEntropyDeficit,eqR,eqD,Finset.card_insert_of_not_mem hi,
    Finset.card_insert_of_not_mem it,Nat.cast_add,Nat.cast_one]
  linarith only [h]

theorem siteResetMixture_exact_rate (u : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (X : H) (p : X.PosSemidef) (t : X.trace.re=1) :
    referenceEntropyDeficit (siteResetMixture u X) (siteResetMixture_psd u u0 u1 X p) ≤
      u*referenceEntropyDeficit X p := by
  apply (siteResetMixture_entropy_bound u u0 u1 X p t).trans
  have bound := retainProb_supermodular_contraction u u0 u1 (siteSubsetDeficit X p)
    (siteSubset_empty_deficit X p) (fun S T st i it=>siteSubsetDeficit_supermodular X p S T st i it) Finset.univ
  exact bound.trans_eq (congrArg (fun z=>u*z) (siteSubset_univ_deficit X p t))

#print axioms siteSubsetDeficit_supermodular
#print axioms siteResetMixture_exact_rate
end
end LeanSuite.PPTSlot
