import Suite.PPTV23UniformPathTime

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem stepPaths_scalar_trace (F : I→I→L) (a : I→I→ℝ)
    (tr : ∀ i j X,(F i j X).trace=(a i j:ℂ)*X.trace)
    (p : ℕ) (i j : I) (X : M) :
    (stepPathBlocks F p i j X).trace=(pathMass a p i j:ℂ)*X.trace := by
  induction p generalizing j with
  | zero => by_cases h : i=j <;> simp [h,stepPathBlocks,pathMass]
  | succ p ih =>
    simp only [stepPathBlocks,LinearMap.sum_apply,LinearMap.comp_apply,Matrix.trace_sum,tr,ih,
      pathMass,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]

theorem uniformizedBlocks_trace (q : I→I→ℝ) (G : I→I→L) (c : ℝ)
    (tr : ∀ i j X,(G i j X).trace=X.trace) (i j : I) (X : M) :
    (uniformizedBlocks q G c i j X).trace=(totalUniformizedRate q c i j:ℂ)*X.trace := by
  by_cases e : i=j
  · subst j
    simp [uniformizedBlocks,totalUniformizedRate,Matrix.trace_smul,smul_eq_mul,tr,add_mul]
  · simp [uniformizedBlocks,totalUniformizedRate,Matrix.trace_smul,smul_eq_mul,tr,e]

theorem stepPathBlocks_choi_trace_scalar (F : I→I→L) (a : I→I→ℝ)
    (tr : ∀ i j X,(F i j X).trace=(a i j:ℂ)*X.trace)
    (p : ℕ) (i j : I) :
    (J (stepPathBlocks F p i j)).trace=(Fintype.card A:ℂ)*(pathMass a p i j:ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,PPTChoi.choi,Matrix.of_apply]
  change (∑ k,(stepPathBlocks F p i j (Matrix.stdBasisMatrix k k 1)).trace)=_
  simp_rw [stepPaths_scalar_trace F a tr]
  simp [Matrix.stdBasisMatrix,Matrix.trace,nsmul_eq_mul]

theorem reversibleReadout_trace_actual (q : I→I→ℝ) (G : I→I→L) (d c t : ℝ)
    (hc : 0<c) (ht : 0≤t) (hq : ∀ i j,0≤q i j) (hu : ∀ i,sourceExitRate q i≤c)
    (tr : ∀ i j X,(G i j X).trace=X.trace) (i j : I) :
    (J (reversibleReadout q G d t i j)).trace.re=(Fintype.card A:ℝ)*totalContinuousMass q c t i j := by
  let trace : C→ₗ[ℂ]ℂ := Matrix.traceLinearMap (A×A) ℂ ℂ
  have s := (reversibleReadout_actual_path_series q G d c t hc.ne' i j).map
    (trace.restrictScalars ℝ) (LinearMap.continuous_of_finiteDimensional trace)
  let f := totalUniformizedRate q c
  have eq (p : ℕ) :
      trace (poissonWeight (c*t) p•J (stepPathBlocks (uniformizedBlocks q G c) p i j)) =
        ((poissonWeight (c*t) p*pathMass f p i j:ℝ):ℂ)*(Fintype.card A:ℂ) := by
    change (trace.restrictScalars ℝ) (_•_) = _
    rw [map_smul]
    change (poissonWeight (c*t) p:ℂ) * (J (stepPathBlocks (uniformizedBlocks q G c) p i j)).trace=_
    rw [stepPathBlocks_choi_trace_scalar _ f (uniformizedBlocks_trace q G c tr),Complex.ofReal_mul]
    ring
  change HasSum (fun p => trace (poissonWeight (c*t) p•J (stepPathBlocks (uniformizedBlocks q G c) p i j)))
    ((J (reversibleReadout q G d t i j)).trace) at s
  simp_rw [eq] at s
  have v := (totalContinuousMass_summable q c t hc ht hq hu i j).hasSum.smul_const (Fintype.card A:ℂ)
  have p := s.unique v
  have h := congrArg Complex.re p
  simpa [Complex.mul_re,f,totalContinuousMass,mul_comm] using h

#print axioms reversibleReadout_trace_actual
end
end LeanSuite.PPTSlot
