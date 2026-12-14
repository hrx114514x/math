import Suite.PPTV24LocalMeasurementConditioning
import Suite.PPTV24ProbeSeparatingScore
import Suite.PPTV24AdaptiveProductTest
import Suite.PPTV22TraceDominates
namespace LeanSuite.PPTSlot
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
variable {A B U V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
local notation "D" => Matrix ((A×U)×(B×V)) ((A×U)×(B×V)) ℂ
local notation "H" => Matrix (A×B) (A×B) ℂ
def swapTrials (X : D) : Matrix ((U×A)×(V×B)) ((U×A)×(V×B)) ℂ :=
  fun i j => X ((i.1.2,i.1.1),(i.2.2,i.2.1)) ((j.1.2,j.1.1),(j.2.2,j.2.1))

theorem swapTrials_separable (X : D) (hx : productSeparable X) : productSeparable (swapTrials X) := by
  rcases hx with ⟨n,a,b,w,hw,rfl⟩
  refine ⟨n,fun k i => a k (i.2,i.1),fun k i => b k (i.2,i.1),w,hw,?_⟩
  ext i j
  simp [swapTrials,Matrix.sum_apply,Matrix.smul_apply,prodVec,pairOuter]

def firstMarginal (X : D) : H := measureRest (1 : Matrix U U ℂ) (1 : Matrix V V ℂ) (swapTrials X)

theorem firstMarginal_separable (X : D) (hx : productSeparable X) : productSeparable (firstMarginal X) :=
  local_conditioning_preserves_separable _ _ Matrix.PosSemidef.one Matrix.PosSemidef.one _ (swapTrials_separable X hx)

theorem firstMarginal_apply (X : D) (i j : A×B) :
    firstMarginal X i j=∑ u : U, ∑ v : V, X ((i.1,u),(i.2,v)) ((j.1,u),(j.2,v)) := by
  simp [firstMarginal,measureRest,swapTrials,Matrix.one_apply,ite_mul,mul_ite]

theorem measured_trace_marginal_trace (E : Matrix A A ℂ) (F : Matrix B B ℂ) (X : D) :
   (measureRest E F X).trace=((E⊗ₖF)*firstMarginal X).trace := by
  rw [local_conditioning_trace_is_product_rule]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    firstMarginal_apply,Finset.mul_sum]
  let f (s : U×V) (t : (A×B)×(A×B)) : ℂ :=
    E t.1.1 t.2.1 * F t.1.2 t.2.2 * X ((t.2.1,s.1),(t.2.2,s.2)) ((t.1.1,s.1),(t.1.2,s.2))
  have left : (∑ i : U, ∑ j : V, ∑ a' : A, ∑ a : A, ∑ b' : B, ∑ b : B,
    E a' a * F b' b * X ((a,i),(b,j)) ((a',i),(b',j))) = ∑ s,∑ t,f s t := by
    simp only [Fintype.sum_prod_type,f]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  rw [left,Finset.sum_comm]
  simp only [Fintype.sum_prod_type,f]

theorem firstMarginal_trace (X : D) : (firstMarginal X).trace=X.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,firstMarginal_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

variable [Nonempty A] [Nonempty B]

theorem probe_local_nonnegative (X : H) (hx : productSeparable X) : X.PosSemidef := by
  rcases hx with ⟨n,u,v,w,hw,rfl⟩
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0:H).PosSemidef)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (LeanSuite.GlueV10.real_smul_psd _ (hw i) (pure_prod_psd _ _)).add ih

theorem first_probe_score_homogeneous (X : H) (hx : productSeparable X)
    (z : probeOutcome A × probeOutcome B→ℝ) (q : ℝ)
    (hs : ∀ Y ∈ normalizedProductSep A B, (∑ i,probeLawLinear Y i*z i)≤q) :
    (∑ i,probeLawLinear X i*z i)≤X.trace.re*q := by
  by_cases h0 : X=0
  · simp [h0]
  have hp := psd_trace_pos_of_nonzero X (probe_local_nonnegative X hx) h0
  let t := X.trace.re
  let Y := t⁻¹•X
  have tn : t≠0 := hp.ne'
  have hY : Y∈normalizedProductSep A B := by
    refine ⟨productSeparable_nonneg_smul _ hx _ (inv_nonneg.mpr hp.le),?_⟩
    change (t⁻¹•X).trace.re=1
    simp [Matrix.trace_smul,Complex.real_smul,Complex.mul_re,←show t=X.trace.re from rfl,tn]
  have hXY : t•Y=X := by simp [Y,smul_smul,tn]
  have h := mul_le_mul_of_nonneg_left (hs Y hY) hp.le
  calc
    _ = t*(∑ i,probeLawLinear Y i*z i) := by
      simp_rw [Finset.mul_sum,←mul_assoc,←smul_eq_mul t (probeLawLinear Y _)]
      rw [← hXY]
      simp
    _ ≤ _ := h


theorem actual_conditional_probe_mgf (X : D) (hx : productSeparable X)
    (z : probeOutcome A × probeOutcome B→ℝ) (q s : ℝ) (s0 : 0≤s)
    (hz : ∀ i, 0≤z i ∧ z i≤1)
    (hs : ∀ Y ∈ normalizedProductSep A B, (∑ i,probeLawLinear Y i*z i)≤q) :
    (∑ i : probeOutcome A × probeOutcome B,
      (measureRest (localProbeEffect i.1) (localProbeEffect i.2) X).trace.re*Real.exp (s*z i))
      ≤ X.trace.re*(1+q*(Real.exp s-1)) := by
  let Y := firstMarginal X
  have hy := firstMarginal_separable X hx
  have hy0 := probe_local_nonnegative Y hy
  have same (i : probeOutcome A × probeOutcome B) :
      (measureRest (localProbeEffect i.1) (localProbeEffect i.2) X).trace.re=probeLawLinear Y i := by
    rw [measured_trace_marginal_trace]
    rfl
  have tot : (∑ i,probeLawLinear Y i)=Y.trace.re := by
    change (∑ i : probeOutcome A × probeOutcome B,productProbeLaw Y i.1 i.2)=_
    rw [Fintype.sum_prod_type,productProbeLaw_sum]
  have e : 0≤Real.exp s-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr s0)
  simp_rw [same]
  calc
    _ ≤ ∑ i, probeLawLinear Y i * (1+z i*(Real.exp s-1)) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (exp_chord_unit _ _ (hz i).1 (hz i).2)
        (productProbeLaw_nonneg Y hy0 i.1 i.2)
    _ = Y.trace.re+(∑ i,probeLawLinear Y i*z i)*(Real.exp s-1) := by
      simp_rw [mul_add,mul_one,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul,tot]
    _ ≤ Y.trace.re+(Y.trace.re*q)*(Real.exp s-1) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right (first_probe_score_homogeneous Y hy z q hs) e) _
    _ = _ := by rw [show Y.trace.re=X.trace.re from congrArg Complex.re (firstMarginal_trace X)]; ring

#print axioms actual_conditional_probe_mgf
end
end LeanSuite.PPTSlot
