import Suite.PPTV24StrictStrongSubadditivity
import Suite.PPTV24SpectralShiftEntropy
import Suite.PPTV24RegularizeMatrix
namespace LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators
open LeanSuite.GlueV10 (marginalL marginalR marginalL_psd marginalR_psd)
noncomputable section
variable {A B C : Type}
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C]
local notation "H" => Matrix ((A×B)×C) ((A×B)×C) ℂ

theorem ssaYZ_regularizeMatrix (X : H) (t : ℝ) :
    ssaYZ (regularizeMatrix X t)=regularizeMatrix (ssaYZ X) ((Fintype.card A:ℝ)*t) := by
  unfold ssaYZ entropySquareReindex
  rw [assoc_submatrix_regularizeMatrix,marginalR_regularizeMatrix]

theorem ssaY_regularizeMatrix (X : H) (t : ℝ) :
    ssaY (regularizeMatrix X t)=regularizeMatrix (ssaY X) ((Fintype.card A:ℝ)*(Fintype.card C:ℝ)*t) := by
  unfold ssaY
  rw [ssaYZ_regularizeMatrix,marginalL_regularizeMatrix]
  congr 1
  ring

theorem strong_subadditivity_spectral_of_strict (X : H) (p : X.PosSemidef)
    (hp : ∀ W : H, ∀ q : W.PosDef, vonNeumannSpectral W q.1+
      vonNeumannSpectral (ssaY W) (marginalL_psd (marginalR_psd (q.posSemidef.submatrix _))).1 ≤
      vonNeumannSpectral (marginalL W) (marginalL_psd q.posSemidef).1+
      vonNeumannSpectral (ssaYZ W) (marginalR_psd (q.posSemidef.submatrix _)).1) :
    vonNeumannSpectral X p.1+
      vonNeumannSpectral (ssaY X) (marginalL_psd (marginalR_psd (p.submatrix _))).1 ≤
      vonNeumannSpectral (marginalL X) (marginalL_psd p).1+
      vonNeumannSpectral (ssaYZ X) (marginalR_psd (p.submatrix _)).1 := by
  have pa : (ssaYZ X).PosSemidef := marginalR_psd (p.submatrix _)
  have pb : (ssaY X).PosSemidef := marginalL_psd pa
  apply spectralShiftEntropy_fourterm_limit _ _ _ _ _ _ _ _ 1
    ((Fintype.card A:ℝ)*(Fintype.card C:ℝ)) (Fintype.card C:ℝ) (Fintype.card A:ℝ)
  intro t ht
  have q := regularizeMatrix_posDef X p t ht
  let W := regularizeMatrix X t
  have yy : ssaY W=regularizeMatrix (ssaY X) ((Fintype.card A:ℝ)*(Fintype.card C:ℝ)*t) :=
    ssaY_regularizeMatrix X t
  have yz : ssaYZ W=regularizeMatrix (ssaYZ X) ((Fintype.card A:ℝ)*t) := ssaYZ_regularizeMatrix X t
  have xy : marginalL W=regularizeMatrix (marginalL X) ((Fintype.card C:ℝ)*t) :=
    marginalL_regularizeMatrix X t
  have ca : 0≤(Fintype.card A:ℝ) := by positivity
  have cc : 0≤(Fintype.card C:ℝ) := by positivity
  have t0 := ht.le
  have entropy_congr {I : Type} [Fintype I] [DecidableEq I] {U V : Matrix I I ℂ}
      (e : U=V) (hU : U.IsHermitian) (hV : V.IsHermitian) :
      vonNeumannSpectral U hU=vonNeumannSpectral V hV := by
    subst V
    rfl
  have py : (regularizeMatrix (ssaY X) ((Fintype.card A:ℝ)*(Fintype.card C:ℝ)*t)).PosSemidef := by
    rw [←yy]
    exact marginalL_psd (marginalR_psd (q.posSemidef.submatrix _))
  have pxy : (regularizeMatrix (marginalL X) ((Fintype.card C:ℝ)*t)).PosSemidef := by
    rw [←xy]
    exact marginalL_psd q.posSemidef
  have pyz : (regularizeMatrix (ssaYZ X) ((Fintype.card A:ℝ)*t)).PosSemidef := by
    rw [←yz]
    exact marginalR_psd (q.posSemidef.submatrix _)
  rw [one_mul, spectralShiftEntropy_eq X p t t0 q.posSemidef,
    spectralShiftEntropy_eq (ssaY X) pb _ (mul_nonneg (mul_nonneg ca cc) t0) py,
    spectralShiftEntropy_eq (marginalL X) (marginalL_psd p) _ (mul_nonneg cc t0) pxy,
    spectralShiftEntropy_eq (ssaYZ X) pa _ (mul_nonneg ca t0) pyz]
  change vonNeumannSpectral W q.1+vonNeumannSpectral (regularizeMatrix (ssaY X) _) py.1 ≤
    vonNeumannSpectral (regularizeMatrix (marginalL X) _) pxy.1+
      vonNeumannSpectral (regularizeMatrix (ssaYZ X) _) pyz.1
  rw [entropy_congr yy.symm py.1 (marginalL_psd (marginalR_psd (q.posSemidef.submatrix _))).1,
    entropy_congr xy.symm pxy.1 (marginalL_psd q.posSemidef).1,
    entropy_congr yz.symm pyz.1 (marginalR_psd (q.posSemidef.submatrix _)).1]
  exact hp W q

theorem strong_subadditivity_spectral (X : H) (p : X.PosSemidef) :
    vonNeumannSpectral X p.1+
      vonNeumannSpectral (ssaY X) (marginalL_psd (marginalR_psd (p.submatrix _))).1 ≤
      vonNeumannSpectral (marginalL X) (marginalL_psd p).1+
      vonNeumannSpectral (ssaYZ X) (marginalR_psd (p.submatrix _)).1 := by
  exact strong_subadditivity_spectral_of_strict X p strict_strong_subadditivity_spectral

#print axioms strong_subadditivity_spectral
end
end LeanSuite.PPTSlot
