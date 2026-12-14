import Suite.PPTV24FastGeneratorAmplifiedCompleteUmegaki
import Mathlib.Analysis.Calculus.MeanValue

namespace LeanSuite.PPTSlot
open scoped Matrix Matrix.L2OpNorm
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi

private def choiToSuperLinear : C→ₗ[ℂ]C :=
  superMatrix.toLinearMap.comp ({
    toFun := mapFromChoi
    map_add' := by
      intro X Y
      apply choi_injective_actual
      rw [choi_mapFromChoi,choi_add_linear,choi_mapFromChoi,choi_mapFromChoi]
    map_smul' := by
      intro c X
      simpa only [RingHom.id_apply] using (mapFromChoi_smul_actual X c) } : C→ₗ[ℂ]E)

private theorem choiToSuperLinear_apply (G : E) :
    choiToSuperLinear (J G)=superMatrix G := by
  change superMatrix (mapFromChoi (J G))=superMatrix G
  apply congrArg (fun F : E=>superMatrix F)
  exact choi_injective_actual (choi_mapFromChoi _)

/-- A literal finite-dimensional, two-sided clock with its Choi
derivative is equal at every time to the exponential of that very
generator. Proof: multiply on the right by the inverse exponential. -/
theorem clock_eq_expGenerator (U : ℝ→E) (G : E)
    (U0 : U 0=LinearMap.id) (UC : ∀ s t,U (s+t)=(U s).comp (U t))
    (hU : HasChoiGenerator U G) : U=expGenerator G := by
  let P (t : ℝ) := superMatrix (U t)
  let B := superMatrix G
  let S : C→L[ℝ]C := (choiToSuperLinear.restrictScalars ℝ).toContinuousLinearMap
  have PD : HasDerivAt P B 0 := by
    have H := S.hasFDerivAt.comp_hasDerivAt 0 hU
    change HasDerivAt (fun t=>choiToSuperLinear (J (U t))) (choiToSuperLinear (J G)) 0 at H
    simpa only [choiToSuperLinear_apply] using H
  have P0 : P 0=1 := by simpa only [P,U0,show (LinearMap.id:E)=1 from rfl,map_one]
  have PC (s t : ℝ) : P (s+t)=P s*P t := by
    change superMatrix (U (s+t))=superMatrix (U s)*superMatrix (U t)
    rw [UC,←map_mul]
    rfl
  have Pd (t : ℝ) : HasDerivAt P (P t*B) t := by
    have tr : HasDerivAt (fun u : ℝ=>u-t) 1 t := (hasDerivAt_id t).sub_const t
    have q := PD.scomp_of_eq t tr (by simp)
    have H := (hasDerivAt_const t (P t)).mul q
    have F : (fun u : ℝ=>P t*P (u-t))=P := by
      funext u
      rw [←PC,show t+(u-t)=u by ring]
    simpa only [Function.comp_apply,one_smul,zero_mul,zero_add,F] using H
  let X (t : ℝ) := NormedSpace.exp ℝ (t•(-B))
  have XD (t : ℝ) : HasDerivAt X (X t*(-B)) t :=
    hasDerivAt_exp_smul_const (𝕂:=ℝ) (-B) t
  have com (t : ℝ) : Commute B (X t) :=
    (((Commute.refl B).neg_right).smul_right t).exp_right ℝ
  have der (t : ℝ) : HasDerivAt (fun u=>P u*X u) 0 t := by
    have D := (Pd t).mul (XD t)
    simp only [mul_assoc, (com t).eq, mul_neg, add_neg_cancel] at D
    exact D
  have X0 : X 0=1 := by simp [X,NormedSpace.exp_zero]
  have Eq : (fun u=>P u*X u)=(fun _ : ℝ=>(1:C)) := by
    refine eq_of_fderiv_eq (fun t=>(der t).differentiableAt) (differentiable_const (1:C)) ?_ 0 ?_
    · intro t
      rw [(der t).hasFDerivAt.fderiv, fderiv_const]
      ext x i j
      simp
    · change P 0*X 0 = 1
      rw [P0,X0,mul_one]
  funext t
  apply superMatrix.injective
  change P t=superMatrix (expGenerator G t)
  rw [expGenerator,AlgEquiv.apply_symm_apply]
  have h := congrFun Eq t
  have e : X t*NormedSpace.exp ℝ (t•B)=1 := by
    have c : Commute (t•(-B)) (t•B) := (((Commute.refl B).neg_left).smul_left t).smul_right t
    change NormedSpace.exp ℝ (t•(-B))*NormedSpace.exp ℝ (t•B)=1
    rw [←NormedSpace.exp_add_of_commute c,smul_neg,neg_add_cancel,NormedSpace.exp_zero]
  have result := congrArg (fun R : C=>R*NormedSpace.exp ℝ (t•B)) h
  change (P t*X t)*NormedSpace.exp ℝ (t•B)=1*NormedSpace.exp ℝ (t•B) at result
  rw [mul_assoc,e,mul_one,one_mul] at result
  exact result

theorem FastResetThreshold.clock_eq_expGenerator {m : ℕ} {γ : ℝ}
    (W : FastResetThreshold m γ) (G : Matrix W.K W.K ℂ→ₗ[ℂ]Matrix W.K W.K ℂ)
    (D : HasChoiGenerator W.unitClock G) : W.unitClock=expGenerator G :=
  LeanSuite.PPTSlot.clock_eq_expGenerator _ _ W.unitClock_zero W.unitClock_comp D

attribute [local instance] ExactPPTFarMarkov.f ExactPPTFarMarkov.d ExactPPTFarMarkov.nf

theorem ExactPPTFarMarkov.clock_eq_expGenerator {m : ℕ} {ε : ℝ}
    (H : ExactPPTFarMarkov m ε) (G : Matrix H.K H.K ℂ→ₗ[ℂ]Matrix H.K H.K ℂ)
    (D : HasChoiGenerator H.P G) : H.P=expGenerator G :=
  LeanSuite.PPTSlot.clock_eq_expGenerator _ _ H.zero H.comp D

#print axioms clock_eq_expGenerator
end
end LeanSuite.PPTSlot
