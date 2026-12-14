import Suite.PPTV24FastResetThreshold
import Suite.PPTV22DiamondBound
namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
local notation "Mat" => fun A : Type => Matrix A A ℂ
local notation "J" => PPTChoi.choi
variable {m : ℕ} {γ : ℝ}

def FastResetThreshold.unitClock (W : FastResetThreshold m γ) (t : ℝ) : Mat W.K→ₗ[ℂ]Mat W.K :=
  semigroupReset W.V γ (W.τ*t)

theorem FastResetThreshold.reset_exact (W : FastResetThreshold m γ) (t : ℝ) :
    W.unitClock t = semigroupReset (fun t => W.V (W.τ*t)) (γ*W.τ) t := by
  unfold FastResetThreshold.unitClock semigroupReset
  rw [mul_assoc]

theorem FastResetThreshold.unitClock_zero (W : FastResetThreshold m γ) :
    W.unitClock 0=LinearMap.id := by
  simp [FastResetThreshold.unitClock,semigroupReset,mixDepolarize,W.Vzero]

theorem FastResetThreshold.unitClock_comp (W : FastResetThreshold m γ) (s t : ℝ) :
    W.unitClock (s+t)=(W.unitClock s).comp (W.unitClock t) := by
  unfold FastResetThreshold.unitClock
  rw [mul_add,semigroupReset_semigroup W.V γ W.Vcomp (fun t => (W.Vbalance t).1)
    (fun t => (W.Vbalance t).2)]

theorem FastResetThreshold.unitClock_channel (W : FastResetThreshold m γ) (γ0 : 0≤γ)
    (t : ℝ) (t0 : 0≤t) :
    W.unitClock t 1=1 ∧ (∀ X,(W.unitClock t X).trace=X.trace) ∧ (J (W.unitClock t)).PosSemidef := by
  have τ0 : 0≤W.τ := by linarith [W.time_lo]
  have h := mixDepolarize_balanced _ (W.Vbalance (W.τ*t)).1 (W.Vbalance (W.τ*t)).2
    (Real.exp (-(γ*(W.τ*t))))
  refine ⟨h.1,h.2,?_⟩
  unfold FastResetThreshold.unitClock semigroupReset mixDepolarize
  rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
  have ex : Real.exp (-(γ*(W.τ*t)))≤1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg γ0 (mul_nonneg τ0 t0)))
  exact (LeanSuite.GlueV10.real_smul_psd _ (Real.exp_nonneg _) (W.Vcp _ (mul_nonneg τ0 t0))).add
    (LeanSuite.GlueV10.real_smul_psd _ (sub_nonneg.mpr ex) depolarize_choi_rational_ppt.1)

theorem FastResetThreshold.unitClock_HS (W : FastResetThreshold m γ) (t : ℝ) :
    HSSelfAdjoint (W.unitClock t) :=
  mixDepolarize_selfadjoint _ (W.Vsym _) _

theorem FastResetThreshold.unitClock_cont (W : FastResetThreshold m γ) :
    Continuous (fun t => J (W.unitClock t)) := by
  simp only [FastResetThreshold.unitClock,semigroupReset,mixDepolarize,choi_add_linear,choi_smul_linear,Complex.ofReal_sub,Complex.ofReal_one]
  have ur : Continuous (fun t : ℝ => (Real.exp (-(γ*(W.τ*t))):ℂ)) := by fun_prop
  exact (ur.smul (W.Vcont.comp (continuous_const.mul continuous_id))).add
    ((continuous_const.sub ur).smul continuous_const)

theorem FastResetThreshold.unitClock_primitive (W : FastResetThreshold m γ) (γp : 0<γ) :
    Tendsto (fun t => J (W.unitClock t)) atTop (𝓝 (J (depolarizeMap:Mat W.K→ₗ[ℂ]Mat W.K))) := by
  have τ0 : 0<W.τ := by linarith [W.time_lo]
  exact (semigroupReset_limit W.V γ γp (fun t _ => (W.Vbalance t).2) W.Vcp).comp
    ((tendsto_const_mul_atTop_of_pos τ0).mpr tendsto_id)

theorem FastResetThreshold.unitClock_diamond_close (W : FastResetThreshold m γ) :
    ProjectiveDiamondLE (W.unitClock 1-depolarizeMap) (2*Real.exp (-(γ*W.τ))) := by
  have τ0 : 0≤W.τ := by linarith [W.time_lo]
  let w := Real.exp (-(γ*W.τ))
  have e : W.unitClock 1-depolarizeMap=((w:ℝ):ℂ)•(W.V W.τ-depolarizeMap) := by
    unfold FastResetThreshold.unitClock semigroupReset mixDepolarize
    rw [mul_one]
    dsimp [w]
    push_cast
    module
  rw [e]
  exact channel_difference_projectiveDiamond _ _ (W.Vcp _ τ0)
    depolarize_choi_rational_ppt.1 (W.Vbalance _).2 (depolarize_bistock_actual).2 w (Real.exp_pos _)

theorem finite_reset_clock_fast_and_close (m : ℕ) (hm : 2≤m) (a η : ℝ) (ap : 0≤a) (ηp : 0<η) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ,
      a<γ*W.τ ∧ ∃ d : ℝ,d<η ∧ ProjectiveDiamondLE (W.unitClock 1-depolarizeMap) d := by
  let γ := 2*(max a (Real.log (2/η))+1)
  have ga : 2*a<γ := by dsimp [γ]; linarith [le_max_left a (Real.log (2/η))]
  have gp : 0<γ := by linarith
  have gb : 2*Real.log (2/η)<γ := by dsimp [γ]; linarith [le_max_right a (Real.log (2/η))]
  obtain ⟨W⟩ := finite_fast_reset_exact_threshold m hm γ gp
  have cut : γ/2<γ*W.τ := by nlinarith [mul_lt_mul_of_pos_left W.time_lo gp]
  refine ⟨γ,gp,W,by linarith,2*Real.exp (-(γ*W.τ)),?_,W.unitClock_diamond_close⟩
  have d : Real.exp (-(γ*W.τ))<Real.exp (-(Real.log (2/η))) := by
    apply Real.exp_lt_exp.mpr
    linarith
  rw [Real.exp_neg (Real.log (2/η)),Real.exp_log (div_pos (by norm_num) ηp)] at d
  have e : (2/η:ℝ)⁻¹=η/2 := by field_simp
  rw [e] at d
  linarith

#print axioms finite_reset_clock_fast_and_close
end
end LeanSuite.PPTSlot
