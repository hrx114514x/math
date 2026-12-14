import Suite.PPTActivationHalfCoreVariance
import Suite.PPTV23PSDUniformEntries
import Suite.PPTV22TraceProjective
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 3800000
variable {D : Type} [Fintype D] [DecidableEq D]
local notation "C" => Matrix D D ℂ

def convexNoiseMix (t : ℝ) (A B : C) : C := (t:ℂ)•A + ((1-t:ℝ):ℂ)•B

def finiteHermitianTraceDistance (A B : C) (h : (A-B).IsHermitian) : ℝ :=
  (∑ i,|h.eigenvalues i|)/2

theorem convex_noise_trace_distance_bound
    (A B : C) (a : A.PosSemidef) (b : B.PosSemidef)
    (atr : A.trace=1) (bt : B.trace=1) (t : ℝ) (t0 : 0≤t) (t1 : t≤1)
    (h : (convexNoiseMix t A B-B).IsHermitian) :
    finiteHermitianTraceDistance (convexNoiseMix t A B) B h≤t := by
  let F := convexNoiseMix t A B-B
  have dif : F=(t:ℂ)•(A-B) := by
    ext i j
    simp only [F,convexNoiseMix,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  let U : C := h.eigenvectorUnitary
  have uL : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have uR : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  let RA := Uᴴ*A*U
  let RB := Uᴴ*B*U
  have rp : RA.PosSemidef := a.conjTranspose_mul_mul_same U
  have sp : RB.PosSemidef := b.conjTranspose_mul_mul_same U
  have spec : Uᴴ*F*U=Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ)) :=
    h.star_mul_self_mul_eq_diagonal
  have diag : Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ))=(t:ℂ)•(RA-RB) := by
    rw [←spec,dif]
    simp only [RA,RB,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,sub_mul]
  have eig (i : D) : h.eigenvalues i=t*((RA i i).re-(RB i i).re) := by
    have d := congrFun (congrFun diag i) i
    have e := congrArg Complex.re d
    simpa only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using e
  have trace (X : C) : (Uᴴ*X*U).trace=X.trace := by
    rw [Matrix.trace_mul_cycle,uR,Matrix.one_mul]
  have ra : ∑ i,(RA i i).re=1 := by
    change ∑ i,((Uᴴ*A*U) i i).re=1
    rw [←Complex.re_sum]
    change (Uᴴ*A*U).trace.re=1
    rw [trace,atr,Complex.one_re]
  have rb : ∑ i,(RB i i).re=1 := by
    change ∑ i,((Uᴴ*B*U) i i).re=1
    rw [←Complex.re_sum]
    change (Uᴴ*B*U).trace.re=1
    rw [trace,bt,Complex.one_re]
  have bound : ∑ i,|h.eigenvalues i|≤∑ i,t*((RA i i).re+(RB i i).re) := by
    apply Finset.sum_le_sum
    intro i _
    rw [eig,abs_mul,abs_of_nonneg t0]
    apply mul_le_mul_of_nonneg_left _ t0
    have x := psd_diagonal_nonneg _ rp i
    have y := psd_diagonal_nonneg _ sp i
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [←Finset.mul_sum,Finset.sum_add_distrib,ra,rb] at bound
  unfold finiteHermitianTraceDistance
  linarith

theorem noise_mixture_score_and_ratio (A B W : C) (b : B.PosSemidef) (p : W.PosSemidef)
    (win : (W*A).trace.re=1) (s : ℝ) (s0 : 0<s) (s1 : s≤1) :
    Real.sqrt s ≤ (W*convexNoiseMix (Real.sqrt s) A B).trace.re ∧
      (Real.sqrt s)⁻¹≤(W*convexNoiseMix (Real.sqrt s) A B).trace.re/s := by
  have s2 : Real.sqrt s≤1 := by simpa using Real.sqrt_le_sqrt s1
  have m := psd_product_trace_re_nonneg _ _ p b
  have sc : (W*convexNoiseMix (Real.sqrt s) A B).trace.re =
      Real.sqrt s+(1-Real.sqrt s)*(W*B).trace.re := by
    simp only [convexNoiseMix,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Complex.add_re,
      Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,win,mul_one]
  have g : Real.sqrt s ≤ (W*convexNoiseMix (Real.sqrt s) A B).trace.re := by
    rw [sc]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr s2) m)
  refine ⟨g,?_⟩
  apply (le_div_iff₀ s0).mpr
  have eq : (Real.sqrt s)⁻¹*s=Real.sqrt s := by
    conv_lhs => arg 2; rw [←Real.sq_sqrt s0.le]
    rw [pow_two,←mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 s0).ne',one_mul]
  rwa [eq]

#print axioms convex_noise_trace_distance_bound
#print axioms noise_mixture_score_and_ratio
end
end PPTActivationSchmidt
