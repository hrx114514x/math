import Suite.PPTV24PetzLiftTrace
import Suite.PPTV24RelativeModularMatrix
import Suite.PPTV24FlagBathCP
import Suite.PPTV24AmplifiedReferenceEntropy
import Suite.PPTV24ProbeTraceDual
import Suite.PPTV23PositiveOpen
import Suite.PPTV22TraceProjective
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
variable {R A : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix R R ℂ
local notation "H" => Matrix (R×A) (R×A) ℂ

theorem petz_marginal_strict (X : H) (p : X.PosDef) : (marginalL X).PosDef := by
  obtain ⟨ε,ep,e⟩ := posDef_margin_exists X p
  have hp : (marginalL X).PosSemidef := by
    apply spectral_ref_marginal_psd _ p.posSemidef
  refine ⟨hp.1,?_⟩
  intro x x0
  let P := (pairOuter x x)⊗ₖ(1:Matrix A A ℂ)
  have hP : P.PosSemidef := kronecker_psd_explicit _ _ (flag_outer_psd x) Matrix.PosSemidef.one
  have hPt : 0<P.trace := by
    have tr := trace_psd_complex_nonneg _ hP
    apply Complex.pos_iff.mpr
    refine ⟨?_,(Complex.le_def.mp tr).2⟩
    have e' : P.trace.re=(Fintype.card A:ℝ)*quadSize x := by
      dsimp [P]
      rw [Matrix.trace_kronecker,Matrix.trace_one]
      simp [Complex.mul_re,mul_comm,trace_outer_self_real]
    rw [e']
    exact mul_pos (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card A))
      (quadSize_pos_of_ne_zero x x0)
  have a := psd_product_trace_complex_nonneg P _ hP e
  have b : 0<((ε:ℂ)*P.trace) :=
    mul_pos (Complex.pos_iff.mpr ⟨ep,by simp⟩) hPt
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at a
  have c : 0<(P*X).trace := b.trans_le (sub_nonneg.mp a)
  rw [show P=liftReference (pairOuter x x) from rfl,liftReference_trace_marginal,
    Matrix.trace_mul_comm,probe_trace_outer] at c
  exact c

theorem petz_root_inverse_lemmas {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (p : X.PosDef) :
    let U := p.posSemidef.sqrt
    U.IsHermitian ∧ U*U=X ∧ IsUnit U.det ∧ X⁻¹=U⁻¹*U⁻¹ ∧ U*X⁻¹*U=1 := by
  dsimp only
  let U := p.posSemidef.sqrt
  have u := p.posSemidef.posSemidef_sqrt.isHermitian
  have sq : U*U=X := p.posSemidef.sqrt_mul_self
  have k : U.det≠0 := by
    intro z
    have h := probe_posDef_det_ne X p
    rw [←sq,Matrix.det_mul,z,zero_mul] at h
    exact h rfl
  have ku := isUnit_iff_ne_zero.mpr k
  have l : U*U⁻¹=1 := Matrix.mul_nonsing_inv U ku
  have r : U⁻¹*U=1 := Matrix.nonsing_inv_mul U ku
  have eq : X⁻¹=U⁻¹*U⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc
      _ = U*(U*U⁻¹)*U⁻¹ := by rw [←sq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [l,Matrix.mul_one,l]
  refine ⟨u,sq,ku,eq,?_⟩
  change U*X⁻¹*U=1
  rw [eq,←Matrix.mul_assoc U U⁻¹ U⁻¹,l,Matrix.one_mul,r]

#print axioms petz_marginal_strict
#print axioms petz_root_inverse_lemmas
end
end LeanSuite.PPTSlot
