import Suite.PPTV24SpectralMatrixFunction
import Suite.PPTV24InverseCompression
import Suite.PPTV24WeightedResolventLog
import Suite.PPTV15DiagCompletion
namespace LeanSuite.PPTSlot
open LeanSuite.GlueV10 (form)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 900000
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
local notation "C" A => Matrix A A ℂ

theorem probe_form_compression (M : C A) (V : Matrix A B ℂ) (x : B→ℂ) :
    form (Vᴴ*M*V) x x=form M (V*ᵥx) (V*ᵥx) := by
  simp only [form,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem spectral_function_hermitian (f : ℝ→ℝ) (M : C A) (h : M.IsHermitian) :
    (spectralMatrixFunction f M h).IsHermitian := by
  let U : C A := h.eigenvectorUnitary
  change (U*Matrix.diagonal (Complex.ofReal∘f∘h.eigenvalues)*Uᴴ).IsHermitian
  have hd : (Matrix.diagonal (Complex.ofReal∘f∘h.eigenvalues)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp)
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.isHermitian_conjTranspose_mul_mul Uᴴ hd

theorem spectral_function_form_real (f : ℝ→ℝ) (M : C A) (h : M.IsHermitian) (x : A→ℂ) :
    form (spectralMatrixFunction f M h) x x =
      ((∑ i, Complex.normSq (((h.eigenvectorUnitary:C A)ᴴ*ᵥx) i)*f (h.eigenvalues i)):ℝ) := by
  let U : C A := h.eigenvectorUnitary
  let D := Matrix.diagonal (Complex.ofReal∘f∘h.eigenvalues)
  change form (U*D*Uᴴ) x x=_
  have e := probe_form_compression D Uᴴ x
  rw [Matrix.conjTranspose_conjTranspose] at e
  rw [e]
  simpa [D,realDiagonal,Function.comp_def,mul_comm] using
    form_realDiagonal (f∘h.eigenvalues) (Uᴴ*ᵥx)

theorem spectral_function_mass (M : C A) (h : M.IsHermitian) (x : A→ℂ) :
    ∑ i,Complex.normSq (((h.eigenvectorUnitary:C A)ᴴ*ᵥx) i)=quadSize x := by
  have eq : spectralMatrixFunction (fun _ => 1) M h=1 := by
    unfold spectralMatrixFunction
    simp only [Function.comp_def,Complex.ofReal_one,Matrix.diagonal_one,mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have e := spectral_function_form_real (fun _ => 1) M h x
  rw [eq,form_one_real] at e
  exact_mod_cast (by simpa using e.symm :
    ((∑ i,Complex.normSq (((h.eigenvectorUnitary:C A)ᴴ*ᵥx) i)):ℂ)=((quadSize x:ℝ):ℂ))

theorem probe_form_isometry_quad (V : Matrix A B ℂ) (h : Vᴴ*V=1) (x : B→ℂ) :
    quadSize (V*ᵥx)=quadSize x := by
  have e := probe_form_compression (1:C A) V x
  rw [Matrix.mul_one,h,form_one_real,form_one_real] at e
  exact_mod_cast e.symm

theorem spectral_shift_inverse (M : C A) (p : M.PosDef) (t : ℝ) (t0 : 0≤t) :
    spectralMatrixFunction (fun z => (z+t)⁻¹) M p.1=(M+(t:ℂ)•1)⁻¹ := by
  let U : C A := p.1.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => ((p.1.eigenvalues i+t:ℝ):ℂ))
  let E := Matrix.diagonal (fun i => (((p.1.eigenvalues i+t)⁻¹:ℝ):ℂ))
  have u : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp p.1.eigenvectorUnitary.property
  have u' : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp p.1.eigenvectorUnitary.property
  have e : M+(t:ℂ)•1=U*D*Uᴴ := by
    have h : D=Matrix.diagonal (Complex.ofReal∘p.1.eigenvalues)+(t:ℂ)•1 := by
      ext i j
      by_cases ij : i=j <;> simp [D,Matrix.diagonal_apply,Matrix.one_apply,ij]
    conv_lhs => rw [p.1.spectral_theorem]
    rw [h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,u]
    rfl
  rw [e]
  symm
  apply Matrix.inv_eq_right_inv
  change (U*D*Uᴴ)*(U*E*Uᴴ)=1
  have de : D*E=1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    have h : p.1.eigenvalues i+t≠0 := (add_pos_of_pos_of_nonneg (p.eigenvalues_pos i) t0).ne'
    by_cases ij : i=j
    · subst j
      have hc : ((p.1.eigenvalues i+t:ℝ):ℂ)≠0 := by exact_mod_cast h
      simpa only [D,E,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Complex.ofReal_inv] using mul_inv_cancel₀ hc
    · simp [D,E,Matrix.diagonal_apply,Matrix.one_apply,ij]
  calc
    _ = U*(D*(Uᴴ*U)*E)*Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [u',mul_one,de,mul_one,u]

theorem spectral_minus_log_compression (M : C A) (p : M.PosDef)
    (V : Matrix A B ℂ) (v : Vᴴ*V=1) :
    (Vᴴ*spectralMatrixFunction (fun x => -Real.log x) M p.1*V-
      spectralMatrixFunction (fun x => -Real.log x) (Vᴴ*M*V)
        (Matrix.isHermitian_conjTranspose_mul_mul V p.1)).PosSemidef := by
  let D : C B := Vᴴ*M*V
  have inj : Function.Injective V.mulVec := by
    intro x y e
    have z := congrArg (Matrix.mulVec Vᴴ) e
    simp only [Matrix.mulVec_mulVec,v,Matrix.one_mulVec] at z
    exact z
  have cp : D.PosDef := p.conjTranspose_mul_mul_same inj
  let hm := spectralMatrixFunction (fun x => -Real.log x) M p.1
  let hc := spectralMatrixFunction (fun x => -Real.log x) D cp.1
  change (Vᴴ*hm*V-hc).PosSemidef
  refine ⟨(Matrix.isHermitian_conjTranspose_mul_mul V (spectral_function_hermitian _ _ _)).sub
    (spectral_function_hermitian _ _ _),fun x => ?_⟩
  let a (i : A) := Complex.normSq (((p.1.eigenvectorUnitary:C A)ᴴ*ᵥ(V*ᵥ x)) i)
  let b (j : B) := Complex.normSq (((cp.1.eigenvectorUnitary:C B)ᴴ*ᵥx) j)
  have mass : ∑ i,a i=∑ j,b j := by
    dsimp [a,b]
    rw [spectral_function_mass,spectral_function_mass,probe_form_isometry_quad V v]
  have resp (t : ℝ) (t0 : 0≤t) :
      (∑ j,b j/((cp.1.eigenvalues j)+t))≤∑ i,a i/((p.1.eigenvalues i)+t) := by
    have sp : (M+(t:ℂ)•(1:C A)).PosDef :=
      p.add_posSemidef (LeanSuite.GlueV10.real_smul_psd _ t0 Matrix.PosSemidef.one)
    have h2 := inverse_compression_difference_isPSD _ sp V v
    have e : Vᴴ*(M+(t:ℂ)•(1:C A))*V=D+(t:ℂ)•1 := by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,v]
    rw [e,←spectral_shift_inverse M p t t0,←spectral_shift_inverse D cp t t0] at h2
    have h := h2.2 x
    change 0≤form (_-_) x x at h
    simp only [form,Matrix.sub_mulVec,dotProduct_sub] at h
    change 0≤form (_*_*_) x x-form _ x x at h
    rw [probe_form_compression,spectral_function_form_real,spectral_function_form_real] at h
    have z := (Complex.le_def.mp h).1
    simp only [Complex.zero_re,Complex.sub_re,Complex.ofReal_re] at z
    simpa only [a,b,div_eq_mul_inv] using sub_nonneg.mp z
  have L := weightedResolvent_log_order a p.1.eigenvalues b cp.1.eigenvalues
    p.eigenvalues_pos cp.eigenvalues_pos mass resp
  change 0≤form (Vᴴ*hm*V-hc) x x
  simp only [form,Matrix.sub_mulVec,dotProduct_sub]
  change 0≤form (Vᴴ*hm*V) x x-form hc x x
  rw [probe_form_compression,spectral_function_form_real,spectral_function_form_real]
  apply Complex.nonneg_iff.mpr
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_self,and_true]
  simp_rw [mul_neg,Finset.sum_neg_distrib]
  exact sub_nonneg.mpr (neg_le_neg L)

#print axioms spectral_minus_log_compression
end
end LeanSuite.PPTSlot
