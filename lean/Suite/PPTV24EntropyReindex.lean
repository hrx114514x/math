import Suite.PPTV24RightReferenceUmegaki
import Suite.PPTV24UmegakiStrictPartialTrace
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 2000000
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
local notation "M" => Matrix A A ℂ

def entropySquareReindex (e : A≃B) (X : M) : Matrix B B ℂ := X.submatrix e.symm e.symm

theorem entropySquareReindex_trace (e : A≃B) (X : M) :
    (entropySquareReindex e X).trace=X.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,entropySquareReindex,Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun a=>X a a)

theorem entropySquareReindex_mul (e : A≃B) (X Y : M) :
    entropySquareReindex e X*entropySquareReindex e Y=entropySquareReindex e (X*Y) :=
  Matrix.submatrix_mul_equiv X Y e.symm e.symm e.symm

theorem entropySquareReindex_adjoint (e : A≃B) (X : M) :
    (entropySquareReindex e X)ᴴ=entropySquareReindex e Xᴴ :=
  Matrix.conjTranspose_submatrix X e.symm e.symm

theorem entropySquareReindex_one (e : A≃B) :
    entropySquareReindex e (1:M)=1 := Matrix.submatrix_one_equiv e.symm

theorem entropySquareReindex_posDef (e : A≃B) (X : M) (p : X.PosDef) :
    (entropySquareReindex e X).PosDef := by
  apply probe_psd_nonsingular_posDef _ (p.posSemidef.submatrix _)
  change (Matrix.reindex e e X).det≠0
  rw [Matrix.det_reindex_self]
  exact probe_posDef_det_ne _ p

theorem entropySquareReindex_spectralFunction (e : A≃B) (f : ℝ→ℝ) (X : M)
    (h : X.IsHermitian) (h' : (entropySquareReindex e X).IsHermitian) :
    spectralMatrixFunction f (entropySquareReindex e X) h'=
      entropySquareReindex e (spectralMatrixFunction f X h) := by
  let U : M := h.eigenvectorUnitary
  let V := entropySquareReindex e U
  have uu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have u'u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have vv : V*Vᴴ=1 := by
    dsimp [V]
    rw [entropySquareReindex_adjoint,entropySquareReindex_mul,uu,entropySquareReindex_one]
  have v'v : Vᴴ*V=1 := by
    dsimp [V]
    rw [entropySquareReindex_adjoint,entropySquareReindex_mul,u'u,entropySquareReindex_one]
  let x : B→ℝ := h.eigenvalues∘e.symm
  have hx : entropySquareReindex e X=V*Matrix.diagonal (Complex.ofReal∘x)*Vᴴ := by
    have H : X=U*Matrix.diagonal (Complex.ofReal∘h.eigenvalues)*Uᴴ := h.spectral_theorem
    have hd : entropySquareReindex e (Matrix.diagonal (Complex.ofReal∘h.eigenvalues))=
        Matrix.diagonal (Complex.ofReal∘x) := Matrix.submatrix_diagonal_equiv _ _
    rw [H,←entropySquareReindex_mul,←entropySquareReindex_mul,hd,←entropySquareReindex_adjoint]
  rw [spectralMatrixFunction_from_diagonalization _ _ _ V vv v'v x hx]
  dsimp [spectralMatrixFunction,V]
  rw [←entropySquareReindex_mul,←entropySquareReindex_mul,←entropySquareReindex_adjoint]
  have hd : entropySquareReindex e (Matrix.diagonal (Complex.ofReal∘f∘h.eigenvalues)) =
      Matrix.diagonal (Complex.ofReal∘f∘x) :=
    Matrix.submatrix_diagonal_equiv (Complex.ofReal∘f∘h.eigenvalues) e.symm
  rw [hd]

theorem spectralUmegakiFinite_reindex (e : A≃B) (X Y : M)
    (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hx' : (entropySquareReindex e X).IsHermitian) (hy' : (entropySquareReindex e Y).IsHermitian) :
    spectralUmegakiFinite (entropySquareReindex e X) (entropySquareReindex e Y) hx' hy' =
      spectralUmegakiFinite X Y hx hy := by
  unfold spectralUmegakiFinite
  rw [entropySquareReindex_spectralFunction e _ X hx hx',entropySquareReindex_spectralFunction e _ Y hy hy']
  simp only [entropySquareReindex_mul,entropySquareReindex_trace]

#print axioms spectralUmegakiFinite_reindex
end
end LeanSuite.PPTSlot
