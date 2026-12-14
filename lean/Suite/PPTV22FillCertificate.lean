import Suite.PPTV22FilledBlocks
import Suite.PPTV15RealTraceProducts

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]

theorem fillTransitionMap_certificate (D E : ∀ i, Matrix (H i) (H i) ℂ)
    (s : I→I→ℝ) (hs : ∀ i j, 0≤s i j)
    (dp : ∀ i, (D i).PosSemidef) (ep : ∀ i, (E i).PosSemidef)
    (ds : ∀ i, (D i)ᵀ=D i) (es : ∀ i, (E i)ᵀ=E i) (i j : I) :
    let C := PPTChoi.choi (fillTransitionMap H D E (fun i j => (s i j:ℂ)) i j)
    C.PosSemidef ∧ ptWord C=C ∧ ptLabel C=C ∧ productSeparable C := by
  dsimp only
  let c := (s i j:ℂ)/((D i).trace*(E j).trace)
  have c0 : 0≤c := by
    exact div_nonneg (by exact Complex.nonneg_iff.mpr ⟨by simpa using hs i j,by simp⟩)
      (mul_nonneg (trace_psd_complex_nonneg _ (dp i)) (trace_psd_complex_nonneg _ (ep j)))
  have ce : (c.re:ℂ)=c := by
    apply Complex.ext
    · simp
    · simp [(Complex.nonneg_iff.mp c0).2]
  have hp := prepareMap_choi_ppt (D i) (E j) (dp i) (ep j) (ds i) (es j)
  have he := actual_prepareMap_separable (D i) (E j) (dp i) (ep j) (ds i)
  unfold fillTransitionMap
  rw [choi_smul_linear]
  refine ⟨?_,?_,?_,?_⟩
  · change (c • PPTChoi.choi (prepareMap (D i) (E j))).PosSemidef
    rw [← ce]; exact LeanSuite.GlueV10.real_smul_psd _ (Complex.nonneg_iff.mp c0).1 hp.1
  · rw [ptWord_smul,hp.2.1]
  · change c•ptLabel (PPTChoi.choi (prepareMap (D i) (E j)))=_
    rw [hp.2.2]
  · change productSeparable (c • PPTChoi.choi (prepareMap (D i) (E j)))
    rw [← ce]; exact productSeparable_nonneg_smul _ he _ (Complex.nonneg_iff.mp c0).1

#print axioms fillTransitionMap_certificate
end
end LeanSuite.PPTSlot
