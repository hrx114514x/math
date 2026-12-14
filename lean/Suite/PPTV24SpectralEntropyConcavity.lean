import Suite.PPTV24SpectralEntropy
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

theorem spectral_own_diagonal (X : M) (h : X.IsHermitian) :
    (h.eigenvectorUnitary:M)ᴴ*X*(h.eigenvectorUnitary:M)=Matrix.diagonal (Complex.ofReal∘h.eigenvalues) := by
  let V : M := h.eigenvectorUnitary
  let D := Matrix.diagonal (Complex.ofReal∘h.eigenvalues)
  change Vᴴ*X*V=D
  have v'v : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  calc
    _ = Vᴴ*(V*D*Vᴴ)*V := congrArg (fun Z : M => Vᴴ*Z*V) h.spectral_theorem
    _ = _ := by
      rw [← Matrix.mul_assoc Vᴴ (V*D) Vᴴ,←Matrix.mul_assoc Vᴴ V D,v'v,one_mul,
         Matrix.mul_assoc D Vᴴ V,v'v,mul_one]

theorem spectral_entropy_le_diagonal (X : M) (hx : X.PosSemidef) (V : M)
    (vv : V*Vᴴ=1) (v'v : Vᴴ*V=1) :
    vonNeumannSpectral X hx.1≤∑ i,Real.negMulLog ((Vᴴ*X*V) i i).re := by
  let U : M := hx.1.eigenvectorUnitary
  have uu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hx.1.eigenvectorUnitary.property
  have u'u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hx.1.eigenvectorUnitary.property
  let Q (j : A) : M := Vᴴ*spectralBasisProj U j*V
  let P (i j : A) : ℝ := (Q j i i).re
  have qp (j : A) : (Q j).PosSemidef := (spectralBasisProj_psd U j).conjTranspose_mul_mul_same V
  have rows (i : A) : ∑ j,P i j=1 := by
    have e : (∑ j,Q j)=(1:M) := by
      unfold Q
      rw [←Finset.sum_mul,←Finset.mul_sum,spectralBasisProj_sum _ uu,mul_one,v'v]
    simpa [Matrix.sum_apply,P,Q,Complex.re_sum] using congrArg (fun Z : M => (Z i i).re) e
  have cols (j : A) : ∑ i,P i j=1 := by
    have e : (Q j).trace=1 := by
      unfold Q
      rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,vv,one_mul,spectralBasisProj_trace _ u'u]
    simpa [Matrix.trace,Matrix.diag_apply,P,Complex.re_sum] using congrArg Complex.re e
  have eq (i : A) : ((Vᴴ*X*V) i i).re=∑ j,P i j*hx.1.eigenvalues j := by
    have exp : (Vᴴ*X*V)=∑ j,(hx.1.eigenvalues j:ℂ)•Q j := by
      unfold Q U
      conv_lhs => rw [spectralBasisProj_expansion X hx.1]
      simp_rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    have e := congrArg (fun Z : M => (Z i i).re) exp
    simpa [P,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.re_sum,
      Complex.mul_re,mul_comm] using e
  exact spectral_entropy_stochastic P _ _ (fun i j => spectralDiag_psd _ (qp j) i) rows cols hx.eigenvalues_nonneg eq

theorem spectral_entropy_concave
    (X Y : M) (hx : X.PosSemidef) (hy : Y.PosSemidef) (s : ℝ) (s0 : 0≤s) (s1 : s≤1)
    (Z : M) (z : Z=(s:ℂ)•X+((1-s:ℝ):ℂ)•Y) (hz : Z.PosSemidef) :
    s*vonNeumannSpectral X hx.1+(1-s)*vonNeumannSpectral Y hy.1≤vonNeumannSpectral Z hz.1 := by
  let V : M := hz.1.eigenvectorUnitary
  have vv : V*Vᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hz.1.eigenvectorUnitary.property
  have v'v : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp hz.1.eigenvectorUnitary.property
  have ys : 0≤1-s := sub_nonneg.mpr s1
  let f := Real.negMulLog
  let x (i : A) := ((Vᴴ*X*V) i i).re
  let y (i : A) := ((Vᴴ*Y*V) i i).re
  have hxd : vonNeumannSpectral X hx.1≤∑ i,f (x i) := spectral_entropy_le_diagonal X hx V vv v'v
  have hyd : vonNeumannSpectral Y hy.1≤∑ i,f (y i) := spectral_entropy_le_diagonal Y hy V vv v'v
  have r (i : A) : hz.1.eigenvalues i=s*x i+(1-s)*y i := by
    have E := spectral_own_diagonal Z hz.1
    change Vᴴ*Z*V=_ at E
    conv_lhs at E => rw [z]
    have k := congrArg (fun Z : M => (Z i i).re) E
    simpa [x,y,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.mul_re] using k.symm
  calc
    _ ≤ s*(∑ i,f (x i))+(1-s)*(∑ i,f (y i)) :=
      add_le_add (mul_le_mul_of_nonneg_left hxd s0) (mul_le_mul_of_nonneg_left hyd ys)
    _ = ∑ i,(s*f (x i)+(1-s)*f (y i)) := by simp [Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ _ := by
      unfold vonNeumannSpectral
      apply Finset.sum_le_sum
      intro i _
      rw [r]
      have xi : 0≤x i := spectralDiag_psd _ (hx.conjTranspose_mul_mul_same V) i
      have yi : 0≤y i := spectralDiag_psd _ (hy.conjTranspose_mul_mul_same V) i
      exact Real.concaveOn_negMulLog.2 xi yi s0 ys (by ring)

#print axioms spectral_entropy_concave
end
end LeanSuite.PPTSlot
