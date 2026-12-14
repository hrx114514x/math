import Suite.PPTV23ResetPPT
import Suite.PPTV23ActualClockLate

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi

theorem depolarize_bistock_actual :
    depolarizeMap (1:M)=1 ∧ ∀ X : M,(depolarizeMap X).trace=X.trace := by
  have c : (Fintype.card A:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · simp [depolarizeMap_apply,Matrix.trace_one,c]
  · intro X
    simp [depolarizeMap_apply,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,mul_assoc,mul_left_comm,c]

theorem actual_reset_bistochastic_CP (F : E) (l g t : ℝ) (l0 : 0≤l) (g0 : 0≤g) (t0 : 0≤t)
    (fp : (J F).PosSemidef) (fu : F 1=1) (fT : ∀ X,(F X).trace=X.trace) :
    let R := resetMap F depolarizeMap l g t
    R 1=1 ∧ (∀ X,(R X).trace=X.trace) ∧ (J R).PosSemidef := by
  obtain ⟨u,v⟩ := (depolarize_bistock_actual (A:=A))
  obtain ⟨pu,pt⟩ := poisson_bistochastic_actual F (l*t) fu fT
  have pp := poissonMap_cp F fp (l*t) (mul_nonneg l0 t0)
  let w := Real.exp (-(g*t))
  have w0 : 0≤w := Real.exp_nonneg _
  have w1 : w≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g0 t0))
  dsimp only
  rw [resetMap_decomposition]
  change (((w:ℂ)•poissonMap F (l*t)+((1-w:ℝ):ℂ)•depolarizeMap : E) 1=1) ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,pu,u,← add_smul,Complex.ofReal_sub,
      Complex.ofReal_one,add_sub_cancel,one_smul]
  · intro X
    rw [LinearMap.add_apply,Matrix.trace_add]
    change ((w:ℂ)•poissonMap F (l*t) X).trace+(((1-w:ℝ):ℂ)•depolarizeMap X).trace=X.trace
    rw [Matrix.trace_smul,Matrix.trace_smul,pt X,v X,← add_smul,Complex.ofReal_sub,
      Complex.ofReal_one,add_sub_cancel,one_smul]
  · change (J ((w:ℂ)•poissonMap F (l*t)+((1-w:ℝ):ℂ)•depolarizeMap)).PosSemidef
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
    exact (LeanSuite.GlueV10.real_smul_psd _ w0 pp).add
      (LeanSuite.GlueV10.real_smul_psd _ (sub_nonneg.mpr w1) depolarize_choi_rational_ppt.1)

theorem actual_reset_semigroup (F : E) (l g s t : ℝ) (fu : F 1=1) (fT : ∀ X,(F X).trace=X.trace) :
    resetMap F depolarizeMap l g (s+t)=(resetMap F depolarizeMap l g s).comp
      (resetMap F depolarizeMap l g t) :=
  resetMap_semigroup _ _ _ _ _ _ depolarize_idempotent (depolarize_absorbed F fu) (depolarize_absorbs F fT)

theorem actual_reset_identity (F : E) (l g : ℝ) : resetMap F depolarizeMap l g 0=LinearMap.id := by
  simp [resetMap_decomposition,poissonMap_unit]

theorem actual_reset_near_depolarization (F : E) (l g t : ℝ) (l0 : 0≤l) (t0 : 0≤t)
    (fp : (J F).PosSemidef) (fu : F 1=1) (fT : ∀ X,(F X).trace=X.trace) :
    ProjectiveDiamondLE (resetMap F depolarizeMap l g t-depolarizeMap) (2*Real.exp (-(g*t))) := by
  have eq : resetMap F depolarizeMap l g t-depolarizeMap =
      ((Real.exp (-(g*t)):ℝ):ℂ)•(poissonMap F (l*t)-depolarizeMap) := by
    rw [resetMap_decomposition]
    change ((Real.exp (-(g*t)):ℝ):ℂ)•poissonMap F (l*t)+
      ((1-Real.exp (-(g*t)):ℝ):ℂ)•depolarizeMap-depolarizeMap=_
    push_cast
    module
  rw [eq]
  exact channel_difference_projectiveDiamond _ _ (poissonMap_cp F fp (l*t) (mul_nonneg l0 t0))
    depolarize_choi_rational_ppt.1 (poisson_bistochastic_actual F (l*t) fu fT).2
    (depolarize_bistock_actual (A:=A)).2 _ (Real.exp_pos _)

#print axioms actual_reset_bistochastic_CP
#print axioms actual_reset_near_depolarization
end
end LeanSuite.PPTSlot
