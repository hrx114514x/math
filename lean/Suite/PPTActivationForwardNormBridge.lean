import Suite.PPTActivationEuclidean
namespace PPTActivationForward
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexOrder BigOperators
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
set_option maxHeartbeats 1750000

theorem diagonal_operator_norm_le (d : A→ℂ) (c : ℝ) (c0 : 0≤c) (hd : ∀ i,‖d i‖≤c) :
    ‖Matrix.diagonal d‖≤c := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ c0
  intro v
  have h (i : A) : ((Matrix.toEuclideanCLM (n:=A) (𝕜:=ℂ)) (Matrix.diagonal d) v) i=d i*v i := by
    have e := congrFun (Matrix.piLp_equiv_toEuclideanCLM (Matrix.diagonal d) v) i
    simpa [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply] using e
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c0 (norm_nonneg _))).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [h,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) c0).mpr (hd i)) (sq_nonneg _)

theorem diagonal_operator_norm_ge (d : A→ℂ) (i : A) : ‖d i‖≤‖Matrix.diagonal d‖ := by
  let f := (Matrix.toEuclideanCLM (n:=A) (𝕜:=ℂ)) (Matrix.diagonal d)
  let v : EuclideanSpace ℂ A := EuclideanSpace.single i 1
  have v1 : ‖v‖=1 := by simp [v]
  have fvec : f v=d i • v := by
    apply (WithLp.equiv _ _).injective
    simp only [f,v,Matrix.piLp_equiv_toEuclideanCLM,Matrix.toLin'_apply,
      WithLp.equiv_single,Matrix.diagonal_mulVec_single,WithLp.equiv_smul,mul_one]
    ext j
    simp [Pi.single_apply,Pi.smul_apply]
  have h := f.le_opNorm v
  rw [fvec,norm_smul,v1,mul_one,mul_one] at h
  exact h

theorem matrix_positive_operator_cap_iff (M : Matrix A A ℂ) (pM : M.PosSemidef)
    (c : ℝ) (c0 : 0≤c) :
    ‖M‖≤c ↔ ((c:ℂ)•(1:Matrix A A ℂ)-M).PosSemidef := by
  let u := pM.1.eigenvectorUnitary
  let U : Matrix A A ℂ := u
  let d : A→ℝ := pM.1.eigenvalues
  let G := (c:ℂ)•(1:Matrix A A ℂ)-M
  have uL : Uᴴ*U=1 := unitary.coe_star_mul_self u
  have uR : U*Uᴴ=1 := unitary.coe_mul_star_self u
  have spec : M = U*Matrix.diagonal (fun i=>(d i:ℂ))*Uᴴ := pM.1.spectral_theorem
  have nm : ‖M‖=‖Matrix.diagonal (fun i=>(d i:ℂ))‖ := by
    rw [spec]
    change ‖(u:Matrix A A ℂ)*Matrix.diagonal (fun i=>(d i:ℂ))*(star (u:Matrix A A ℂ))‖=_
    exact (CStarRing.norm_mem_unitary_mul (Matrix.diagonal (fun i=>(d i:ℂ)))
      u.prop ▸ CStarRing.norm_mul_coe_unitary (U*Matrix.diagonal (fun i=>(d i:ℂ))) (star u))
  have dia : Uᴴ*G*U=Matrix.diagonal (fun i=>((c-d i:ℝ):ℂ)) := by
    have hdia : Uᴴ*M*U=Matrix.diagonal (fun i=>(d i:ℂ)) := pM.1.star_mul_self_mul_eq_diagonal
    simp only [G,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,uL,hdia]
    ext i j
    by_cases ij : i=j
    · subst j
      simp [Complex.ofReal_sub]
    · simp [Matrix.one_apply,Matrix.diagonal_apply,ij]
  constructor
  · intro h
    have bd (i : A) : d i≤c := by
      have x := (diagonal_operator_norm_ge (fun j=>(d j:ℂ)) i).trans (nm ▸ h)
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤d i from pM.eigenvalues_nonneg i)] using x
    have p : (Uᴴ*G*U).PosSemidef := by
      rw [dia]
      exact Matrix.posSemidef_diagonal_iff.mpr (fun i=>Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (bd i),by simp⟩)
    have pp := p.mul_mul_conjTranspose_same U
    simpa only [Matrix.mul_assoc,←Matrix.mul_assoc U Uᴴ G,uR,Matrix.one_mul,Matrix.mul_one] using pp
  · intro h
    have P := h.conjTranspose_mul_mul_same U
    rw [dia] at P
    have dcap (i : A) : ‖(d i:ℂ)‖≤c := by
      have h := (Matrix.posSemidef_diagonal_iff.mp P i)
      have hh : 0≤c-d i := (Complex.nonneg_iff.mp h).1
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤d i from pM.eigenvalues_nonneg i)] using (sub_nonneg.mp hh)
    rw [nm]
    exact diagonal_operator_norm_le _ c c0 dcap

#print axioms matrix_positive_operator_cap_iff
end
end PPTActivationForward
