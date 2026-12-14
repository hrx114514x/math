import Suite.PPTV24EntropyReindex

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL marginalR)
noncomputable section
set_option maxHeartbeats 700000
variable {A B C : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C]
local notation "L" => Matrix ((A×B)×C) ((A×B)×C) ℂ
local notation "R" => Matrix (A×(B×C)) (A×(B×C)) ℂ

def ssaYZ (X : L) : Matrix (B×C) (B×C) ℂ :=
  marginalR (entropySquareReindex (Equiv.prodAssoc A B C) X)

def ssaY (X : L) : Matrix B B ℂ := marginalL (ssaYZ X)

theorem entropy_right_marginal_PD (X : Matrix (A×B) (A×B) ℂ) (p : X.PosDef) :
    (marginalR X).PosDef := by
  let e := Equiv.prodComm A B
  have H : marginalL (entropySquareReindex e X)=marginalR X := rfl
  rw [←H]
  exact petz_marginal_strict _ (entropySquareReindex_posDef e X p)

theorem ssaYZ_PD (X : L) (p : X.PosDef) : (ssaYZ X).PosDef :=
  entropy_right_marginal_PD _ (entropySquareReindex_posDef _ _ p)

theorem ssaY_PD (X : L) (p : X.PosDef) : (ssaY X).PosDef :=
  petz_marginal_strict _ (ssaYZ_PD X p)

theorem vonNeumannSpectral_neg_trace {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (h : X.IsHermitian) :
    vonNeumannSpectral X h= -(X*spectralMatrixFunction Real.log X h).trace.re := by
  rw [spectral_trace_against_function]
  simp only [vonNeumannSpectral,Real.negMulLog,neg_mul,Finset.sum_neg_distrib]

theorem entropySquareReindex_entropy {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I≃J) (X : Matrix I I ℂ) (h : X.IsHermitian) (h' : (entropySquareReindex e X).IsHermitian) :
    vonNeumannSpectral (entropySquareReindex e X) h'=vonNeumannSpectral X h := by
  rw [vonNeumannSpectral_neg_trace, vonNeumannSpectral_neg_trace,
    entropySquareReindex_spectralFunction e _ X h h',entropySquareReindex_mul,entropySquareReindex_trace]

def ssaSigma (X : L) : L :=
  entropySquareReindex (Equiv.prodAssoc A B C).symm
    ((1:Matrix A A ℂ)⊗ₖssaYZ X)

theorem ssaSigma_PD (X : L) (p : X.PosDef) : (ssaSigma X).PosDef :=
  entropySquareReindex_posDef _ _ (probe_strict_kronecker _ _ Matrix.PosDef.one (ssaYZ_PD X p))

theorem ssaSigma_reindex (X : L) :
    entropySquareReindex (Equiv.prodAssoc A B C) (ssaSigma X)=
      (1:Matrix A A ℂ)⊗ₖssaYZ X := by
  ext i j
  rfl

theorem ssaSigma_marginal (X : L) :
    marginalL (ssaSigma X)=(1:Matrix A A ℂ)⊗ₖssaY X := by
  ext i j
  simp only [marginalL,ssaSigma,ssaY,entropySquareReindex,Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, Equiv.symm_symm, Matrix.kronecker_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

private theorem umegakiReferenceEq {I : Type} [Fintype I] [DecidableEq I]
    (X Y Z : Matrix I I ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (e : Y=Z) : spectralUmegakiFinite X Y hX hY = spectralUmegakiFinite X Z hX hZ := by
  subst Z
  rfl

private theorem entropyMatrixEq {I : Type} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) (e : X=Y) :
    vonNeumannSpectral X hX=vonNeumannSpectral Y hY := by
  subst Y
  rfl

/-- Strong subadditivity for the real von Neumann spectrum of an actual,
arbitrary strictly PD tripartite matrix; no stationarity or independent
tensor hypothesis is used. The semidefinite extension is separate. -/
theorem strict_strong_subadditivity_spectral (X : L) (p : X.PosDef) :
    vonNeumannSpectral X p.1+vonNeumannSpectral (ssaY X) (ssaY_PD X p).1 ≤
      vonNeumannSpectral (marginalL X) (petz_marginal_strict X p).1+
        vonNeumannSpectral (ssaYZ X) (ssaYZ_PD X p).1 := by
  let e := Equiv.prodAssoc A B C
  let W : R := entropySquareReindex e X
  let S := ssaSigma X
  let r := entropySquareReindex_posDef e X p
  let s := ssaSigma_PD X p
  let s' := entropySquareReindex_posDef e S s
  let hY := ssaY_PD X p
  let hYZ := ssaYZ_PD X p
  have H := spectral_UMegaki_strict_partial_trace X S p s
  have hS := spectralUmegakiFinite_reindex e X S p.1 s.1 r.1 s'.1
  have hh : entropySquareReindex e S=(1:Matrix A A ℂ)⊗ₖssaYZ X := ssaSigma_reindex X
  have hr : ((1:Matrix A A ℂ)⊗ₖmarginalR W).IsHermitian :=
    (probe_strict_kronecker _ _ Matrix.PosDef.one hYZ).1
  have E1 : spectralUmegakiFinite X S p.1 s.1=
      vonNeumannSpectral (ssaYZ X) hYZ.1-vonNeumannSpectral X p.1 := by
    have HE := spectralUmegaki_right_marginal_entropy W r.1 hYZ.1 hr
    have HRe := entropySquareReindex_entropy e X p.1 r.1
    rw [HRe] at HE
    apply hS.symm.trans
    simpa only [hh] using HE
  have E2 : spectralUmegakiFinite (marginalL X) (marginalL S)
      (petz_marginal_strict X p).1 (petz_marginal_strict S s).1 =
      vonNeumannSpectral (ssaY X) hY.1-
        vonNeumannSpectral (marginalL X) (petz_marginal_strict X p).1 := by
    have ey : marginalR (marginalL X)=ssaY X := by
      ext i j
      simp only [marginalR,marginalL,ssaY,ssaYZ,entropySquareReindex,Matrix.submatrix_apply]
      exact Finset.sum_comm
    have href : ((1:Matrix A A ℂ)⊗ₖmarginalR (marginalL X)).IsHermitian := by
      rw [ey]
      exact (probe_strict_kronecker _ _ Matrix.PosDef.one hY).1
    have HE := spectralUmegaki_right_marginal_entropy (marginalL X)
      (petz_marginal_strict X p).1 (entropy_right_marginal_PD _ (petz_marginal_strict X p)).1 href
    have eqRef : marginalL S = (1:Matrix A A ℂ)⊗ₖmarginalR (marginalL X) :=
      (ssaSigma_marginal X).trans (congrArg (fun Z : Matrix B B ℂ => (1:Matrix A A ℂ)⊗ₖZ) ey.symm)
    exact (umegakiReferenceEq _ _ _ (petz_marginal_strict X p).1
      (petz_marginal_strict S s).1 href eqRef).trans
      (HE.trans (congrArg (fun u : ℝ => u - vonNeumannSpectral (marginalL X)
        (petz_marginal_strict X p).1) (entropyMatrixEq _ _ _ hY.1 ey)))
  rw [E1,E2] at H
  exact (by linarith only [H])

#print axioms strict_strong_subadditivity_spectral
end
end LeanSuite.PPTSlot
