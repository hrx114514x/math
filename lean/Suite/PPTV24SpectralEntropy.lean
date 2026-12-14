import Suite.PPTV22TraceDominates
import Suite.PPTV22DiamondBound
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

def vonNeumannSpectral (X : M) (h : X.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (h.eigenvalues i)

theorem spectral_entropy_stochastic (P : A→A→ℝ) (q r : A→ℝ)
    (p0 : ∀ i j,0≤P i j) (p1 : ∀ i,∑ j,P i j=1) (pc : ∀ j,∑ i,P i j=1)
    (q0 : ∀ j,0≤q j) (rs : ∀ i,r i=∑ j,P i j*q j) :
    (∑ j,Real.negMulLog (q j))≤∑ i,Real.negMulLog (r i) := by
  have one (i : A) : (∑ j,P i j*Real.negMulLog (q j))≤Real.negMulLog (r i) := by
    rw [rs i]
    simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum (t:=Finset.univ)
      (w:=P i) (p:=q) (fun j _ => p0 i j) (p1 i) (fun j _ => q0 j)
  calc
    _ = ∑ i,∑ j,P i j*Real.negMulLog (q j) := by
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul,pc,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => one i)

def basisDiagProj (j : A) : M := Matrix.diagonal (Pi.single j 1)
def spectralBasisProj (U : M) (j : A) : M := U*basisDiagProj j*Uᴴ

theorem basisDiagProj_sum : (∑ j : A,basisDiagProj j)=(1:M) := by
  ext i j
  by_cases e : i=j
  · subst j
    simp [basisDiagProj,Matrix.sum_apply,Pi.single_apply]
  · simp [basisDiagProj,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,e]

theorem spectralBasisProj_sum (U : M) (u : U*Uᴴ=1) :
    (∑ j,spectralBasisProj U j)=1 := by
  simp_rw [spectralBasisProj,←Finset.sum_mul,←Finset.mul_sum,basisDiagProj_sum,mul_one,u]

theorem spectralBasisProj_psd (U : M) (j : A) : (spectralBasisProj U j).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  by_cases e : i=j <;> simp [basisDiagProj,Pi.single_apply,e]

theorem spectralBasisProj_trace (U : M) (u : Uᴴ*U=1) (j : A) :
    (spectralBasisProj U j).trace=1 := by
  rw [spectralBasisProj,Matrix.trace_mul_comm,←Matrix.mul_assoc,u,one_mul]
  simp [basisDiagProj,Matrix.trace,Matrix.diag_apply,Pi.single_apply]

theorem spectralBasisProj_expansion (X : M) (h : X.IsHermitian) :
    X=∑ j,(h.eigenvalues j:ℂ)•spectralBasisProj h.eigenvectorUnitary j := by
  let U : M := h.eigenvectorUnitary
  have p : (∑ j,(h.eigenvalues j:ℂ)•basisDiagProj j)=Matrix.diagonal (Complex.ofReal∘h.eigenvalues) := by
    ext i j
    by_cases e : i=j
    · subst j
      simp [basisDiagProj,Matrix.sum_apply,Matrix.smul_apply,Pi.single_apply,
        mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',smul_eq_mul]
    · simp [basisDiagProj,Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply,e]
  calc
    _ = U*Matrix.diagonal (Complex.ofReal∘h.eigenvalues)*Uᴴ := h.spectral_theorem
    _ = _ := by
      rw [←p]
      simp_rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,spectralBasisProj]
      rfl

theorem spectralDiag_psd (X : M) (h : X.PosSemidef) (i : A) : 0≤(X i i).re := by
  have q := h.2 (Pi.single i (1:ℂ))
  simpa [Matrix.mulVec_single_one,←Pi.single_star,single_dotProduct] using (Complex.le_def.mp q).1

theorem spectral_entropy_unital_CP (F : M→ₗ[ℂ]M)
    (fp : ∀ X : M,X.PosSemidef → (F X).PosSemidef) (fu : F 1=1)
    (ft : ∀ X,(F X).trace=X.trace)
    (X : M) (hx : X.PosSemidef) :
    vonNeumannSpectral X hx.1≤vonNeumannSpectral (F X) (fp X hx).1 := by
  let Y := F X
  let hx' := hx.1
  let hy := (fp X hx).1
  let U : M := hx'.eigenvectorUnitary
  let V : M := hy.eigenvectorUnitary
  have uu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hx'.eigenvectorUnitary.property
  have u'u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hx'.eigenvectorUnitary.property
  have vv : V*Vᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hy.eigenvectorUnitary.property
  have v'v : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp hy.eigenvectorUnitary.property
  let Q (j : A) : M := Vᴴ*F (spectralBasisProj U j)*V
  let P (i j : A) : ℝ := (Q j i i).re
  have qp (j : A) : (Q j).PosSemidef := (fp _ (spectralBasisProj_psd U j)).conjTranspose_mul_mul_same V
  have rows (i : A) : ∑ j,P i j=1 := by
    have e : (∑ j,Q j)=(1:M) := by
      unfold Q
      rw [←Finset.sum_mul,←Finset.mul_sum,←map_sum,spectralBasisProj_sum _ uu,fu,mul_one,v'v]
    simpa [Matrix.sum_apply,P,Q,Complex.re_sum] using congrArg (fun Z : M => (Z i i).re) e
  have cols (j : A) : ∑ i,P i j=1 := by
    have e : (Q j).trace=1 := by
      unfold Q
      rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,vv,one_mul,ft,spectralBasisProj_trace _ u'u]
    simpa [Matrix.trace,Matrix.diag_apply,P,Complex.re_sum] using congrArg Complex.re e
  have eq (i : A) : hy.eigenvalues i=∑ j,P i j*hx'.eigenvalues j := by
    let D := Matrix.diagonal (Complex.ofReal∘hy.eigenvalues)
    have dy : Vᴴ*Y*V=D := by
      calc
        _ = Vᴴ*(V*D*Vᴴ)*V := congrArg (fun Z : M => Vᴴ*Z*V) hy.spectral_theorem
        _ = _ := by
          rw [← Matrix.mul_assoc Vᴴ (V*D) Vᴴ,←Matrix.mul_assoc Vᴴ V D,v'v,one_mul,
            Matrix.mul_assoc D Vᴴ V,v'v,mul_one]
    have exp : (Vᴴ*Y*V)=∑ j,(hx'.eigenvalues j:ℂ)•Q j := by
      unfold Y Q U hx'
      conv_lhs => rw [spectralBasisProj_expansion X hx.1,map_sum]
      simp_rw [Matrix.mul_sum,Matrix.sum_mul,map_smul,Matrix.mul_smul,Matrix.smul_mul]
    rw [dy] at exp
    have e := congrArg (fun Z : M => (Z i i).re) exp
    simpa [D,P,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.re_sum,
      Complex.mul_re,mul_comm] using e
  exact spectral_entropy_stochastic P _ _ (fun i j => spectralDiag_psd _ (qp j) i) rows cols hx.eigenvalues_nonneg eq

#print axioms spectral_entropy_unital_CP
end
end LeanSuite.PPTSlot
