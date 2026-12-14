import Suite.PPTV23ClockSuperMatrix
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.Matrix

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Matrix.L2OpNorm Topology
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem diagonal_matrix_exp_real (d : I→ℝ) :
    NormedSpace.exp ℝ (Matrix.diagonal (fun i => (d i:ℂ)))=
      Matrix.diagonal (fun i => (Real.exp (d i):ℂ)) := by
  rw [show NormedSpace.exp ℝ (Matrix.diagonal (fun i => (d i:ℂ))) =
      ∑' n : ℕ, ((n.factorial:ℝ)⁻¹)•(Matrix.diagonal (fun i => (d i:ℂ)))^n from
        (NormedSpace.exp_series_hasSum_exp' _).tsum_eq.symm]
  simp_rw [Matrix.diagonal_pow,← Matrix.diagonal_smul,← Matrix.diagonal_tsum]
  apply congrArg Matrix.diagonal
  funext i
  rw [tsum_apply]
  · simp only [Pi.pow_apply,Pi.smul_apply,← Complex.ofReal_pow,Complex.real_smul,← Complex.ofReal_mul]
    rw [← Complex.ofReal_tsum]
    congr 1
    rw [real_exp_series]
    congr 1
    funext n
    ring
  · have t := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (fun i => (d i:ℂ)))
    exact t.summable

theorem spectral_euler_power_limit (X : M) (p : X.IsHermitian) :
    Tendsto (fun n : ℕ => ((1:M)+((n:ℝ)⁻¹)•X)^n) atTop (𝓝 (NormedSpace.exp ℝ X)) := by
  let U : M := p.eigenvectorUnitary
  let z := p.eigenvalues
  let D : M := Matrix.diagonal (fun i => (z i:ℂ))
  have uh : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp p.eigenvectorUnitary.property
  have hu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp p.eigenvectorUnitary.property
  have XU : X=U*D*Uᴴ := p.spectral_theorem
  let C : M→ₗ[ℂ] M := {
    toFun := fun Y => U*Y*Uᴴ
    map_add' := fun A B => by rw [Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun r Y => by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]
  }
  have cf (Y : M) : C Y=U*Y*Uᴴ := rfl
  have cpow (Y : M) (n : ℕ) : (C Y)^n=C (Y^n) := by
    induction n with
    | zero => simp [cf,hu]
    | succ n ih =>
      rw [pow_succ,ih,pow_succ,cf,cf,cf]
      simp [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U _,uh]
  have CU : C D=X := (cf D).trans XU.symm
  have C1 : C (1:M)=1 := by simp [cf,hu]
  have cont : Continuous (C:M→M) := LinearMap.continuous_of_finiteDimensional _
  have sm (r : ℝ) (X : M) : C (r•X)=r•C X :=
    (C.restrictScalars ℝ).map_smul r X
  have t : Tendsto
      (fun n : ℕ => ((1:M)+((n:ℝ)⁻¹)•D)^n) atTop (𝓝 (NormedSpace.exp ℝ D)) := by
    rw [show D=Matrix.diagonal (fun i => (z i:ℂ)) from rfl,diagonal_matrix_exp_real]
    have q : ∀ n : ℕ, ((1:M)+((n:ℝ)⁻¹)•Matrix.diagonal (fun i => (z i:ℂ)))^n =
        Matrix.diagonal (fun i => (((1+z i/(n:ℝ))^n:ℝ):ℂ)) := by
      intro n
      have oneEq : (1:M)=Matrix.diagonal (fun _ : I => (1:ℂ)) := Matrix.diagonal_one.symm
      rw [oneEq,← Matrix.diagonal_smul,Matrix.diagonal_add,Matrix.diagonal_pow]
      apply congrArg Matrix.diagonal
      funext i
      simp only [Pi.pow_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,← Complex.ofReal_mul,
        Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_one,← div_eq_mul_inv]
      congr 2
      ring
    simp_rw [q]
    have t0 : Tendsto (fun n : ℕ => fun i : I => ((1+z i/(n:ℝ))^n:ℝ)) atTop
        (𝓝 (fun i : I => Real.exp (z i))) := tendsto_pi_nhds.mpr (fun i => tendsto_one_plus_div_pow_exp (z i))
    have contD : Continuous (fun f : I→ℝ => Matrix.diagonal (fun i => (f i:ℂ))) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      by_cases e : i=j
      · simpa [Matrix.diagonal_apply,e] using
          (Complex.continuous_ofReal.comp (continuous_apply i) : Continuous fun f : I→ℝ => (f i:ℂ))
      · simpa [Matrix.diagonal_apply,e] using (continuous_const : Continuous fun _ : I→ℝ => (0:ℂ))
    exact contD.continuousAt.tendsto.comp t0
  have cexp : C (NormedSpace.exp ℝ D)=NormedSpace.exp ℝ X := by
    have e := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) D).map (C.restrictScalars ℝ) cont
    have h : HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹)•X^n) (C (NormedSpace.exp ℝ D)) := by
      convert e using 1
      funext n
      change _=C (((n.factorial:ℝ)⁻¹)•D^n)
      rw [sm,← cpow,CU]
    exact h.unique (NormedSpace.exp_series_hasSum_exp' X)
  have H := cont.continuousAt.tendsto.comp t
  rw [cexp] at H
  apply H.congr
  intro n
  change C ((1+((n:ℝ)⁻¹)•D)^n)=_
  rw [← cpow,map_add,sm,C1,CU]

#print axioms spectral_euler_power_limit
end
end LeanSuite.PPTSlot
