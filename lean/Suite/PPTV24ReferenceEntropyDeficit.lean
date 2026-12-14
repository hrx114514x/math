import Suite.PPTV24SpectralEntropyDiagonal
import Suite.PPTV24AmplifiedReferenceEntropy
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype R] [DecidableEq R]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "C" => Matrix (R×A) (R×A) ℂ
local notation "J" => PPTChoi.choi

theorem spectral_entropy_uniform_product (Y : Matrix R R ℂ) (hy : Y.PosSemidef) (ty : Y.trace.re=1)
    (hp : (Y⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•(1:M))).PosSemidef) :
    vonNeumannSpectral (Y⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•(1:M))) hp.1 =
      vonNeumannSpectral Y hy.1+Real.log (Fintype.card A) := by
  let d : ℝ := Fintype.card A
  have d0 : 0<d := by dsimp [d]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  let U : Matrix R R ℂ := hy.1.eigenvectorUnitary
  have uu : U*Uᴴ=1 := Matrix.mem_unitaryGroup_iff.mp hy.1.eigenvectorUnitary.property
  have u'u : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hy.1.eigenvectorUnitary.property
  let V := U⊗ₖ(1:M)
  have vv : V*Vᴴ=1 := by
    dsimp [V]
    rw [kronecker_conjTranspose_explicit,←Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,mul_one,uu,Matrix.one_kronecker_one]
  have v'v : Vᴴ*V=1 := by
    dsimp [V]
    rw [kronecker_conjTranspose_explicit,←Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,one_mul,u'u,Matrix.one_kronecker_one]
  let q (p : R×A) := hy.1.eigenvalues p.1*d⁻¹
  have qp : ∀ p,0≤q p := fun p=>mul_nonneg (hy.eigenvalues_nonneg p.1) (inv_nonneg.mpr d0.le)
  have kd : Matrix.diagonal (Complex.ofReal∘q)=
      Matrix.diagonal (Complex.ofReal∘hy.1.eigenvalues)⊗ₖ(((d⁻¹:ℝ):ℂ)•(1:M)) := by
    rw [Matrix.smul_one_eq_diagonal,Matrix.diagonal_kronecker_diagonal]
    simp [q,Function.comp_def]
  have e : Y⊗ₖ(((d⁻¹:ℝ):ℂ)•(1:M))=V*Matrix.diagonal (Complex.ofReal∘q)*Vᴴ := by
    rw [kd]
    dsimp [V]
    rw [kronecker_conjTranspose_explicit,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,one_mul,mul_one]
    exact congrArg (fun X : Matrix R R ℂ => X⊗ₖ(((d⁻¹:ℝ):ℂ)•(1:M))) hy.1.spectral_theorem
  rw [spectral_entropy_of_unitary_diagonal _ hp V vv v'v q qp e]
  have sum : (∑ i,hy.1.eigenvalues i)=1 := by
    rw [hermitian_trace_eigs Y hy.1,Complex.re_sum] at ty
    simpa using ty
  have dlog : Real.negMulLog d⁻¹=d⁻¹*Real.log d := by
    simp [Real.negMulLog_def,Real.log_inv]
  simp only [q,Fintype.sum_prod_type,Real.negMulLog_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,vonNeumannSpectral,dlog]
  change (∑ i,d*(d⁻¹*Real.negMulLog (hy.1.eigenvalues i)+hy.1.eigenvalues i*(d⁻¹*Real.log d)))=_
  have part (i : R) : d*(d⁻¹*Real.negMulLog (hy.1.eigenvalues i)+
      hy.1.eigenvalues i*(d⁻¹*Real.log d)) =
      Real.negMulLog (hy.1.eigenvalues i)+hy.1.eigenvalues i*Real.log d := by
    field_simp
  simp_rw [part,Finset.sum_add_distrib,←Finset.sum_mul,sum,one_mul]
  rfl

theorem vonNeumannSpectral_congr {D : Type} [Fintype D] [DecidableEq D]
    (X Y : Matrix D D ℂ) (e : X=Y) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    vonNeumannSpectral X hx=vonNeumannSpectral Y hy := by
  subst Y
  rfl

def referenceEntropyDeficit (X : C) (xp : X.PosSemidef) : ℝ :=
  Real.log (Fintype.card A)+vonNeumannSpectral (marginalL X) (spectral_ref_marginal_psd X xp).1
    -vonNeumannSpectral X xp.1

theorem complete_reference_entropy_deficit_contract (G : L) (cg : (J G).PosSemidef)
    (ug : G 1=1) (tg : ∀ X,(G X).trace=X.trace) (X : C) (xp : X.PosSemidef)
    (xt : X.trace.re=1) (u : ℝ) (u0 : 0≤u) (u1 : u≤1)
    (yp : (amplifiedEndo (mixDepolarize G u) X).PosSemidef) :
    referenceEntropyDeficit (amplifiedEndo (mixDepolarize G u) X) yp≤u*referenceEntropyDeficit X xp := by
  let Y := amplifiedEndo (mixDepolarize G u) X
  let V := amplifiedEndo G X
  let D := amplifiedEndo (depolarizeMap:L) X
  have vp := amplifiedEndo_pos G cg X xp
  have dp := amplifiedEndo_pos (R:=R) (depolarizeMap:L) depolarize_choi_rational_ppt.1 X xp
  have rt : (marginalL X).trace.re=1 := by rwa [link_input_marginal_trace]
  have con := spectral_entropy_concave V D vp dp u u0 u1 Y (amplifiedEndo_mix G u X) yp
  have mon := complete_reference_entropy_unital G cg ug tg X xp
  have ex : vonNeumannSpectral D dp.1=
      vonNeumannSpectral (marginalL X) (spectral_ref_marginal_psd X xp).1+Real.log (Fintype.card A) := by
    have eq : D=marginalL X⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•(1:M)) := by
      change amplifiedEndo depolarizeMap X=_
      rw [amplifiedEndo_depolarizing_exact]
      simp
    have qp : (marginalL X⊗ₖ((((Fintype.card A:ℝ)⁻¹:ℝ):ℂ)•(1:M))).PosSemidef := by
      rw [←eq]
      exact dp
    have z := spectral_entropy_uniform_product (marginalL X) (spectral_ref_marginal_psd X xp) rt qp
    exact (vonNeumannSpectral_congr _ _ eq _ _).trans z
  have my : marginalL Y=marginalL X :=
    amplifiedEndo_marginal _ (mixDepolarize_balanced G ug tg u).2 X
  unfold referenceEntropyDeficit
  have er : vonNeumannSpectral (marginalL Y) (spectral_ref_marginal_psd Y yp).1=
      vonNeumannSpectral (marginalL X) (spectral_ref_marginal_psd X xp).1 := by
    exact vonNeumannSpectral_congr _ _ my _ _
  change _ + vonNeumannSpectral (marginalL Y) _ - vonNeumannSpectral Y _≤_
  rw [er]
  rw [ex] at con
  nlinarith [mul_le_mul_of_nonneg_left mon u0]

#print axioms complete_reference_entropy_deficit_contract
end
end LeanSuite.PPTSlot
