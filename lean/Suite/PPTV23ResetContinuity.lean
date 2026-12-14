import Suite.PPTV23ResetChannel

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi
local notation "C" => Matrix (K×K) (K×K) ℂ

theorem reset_choi_continuous (F D : E) (l g : ℝ) :
    Continuous (fun t => J (resetMap F D l g t)) := by
  change Continuous (fun t => superMatrixChoi (resetFunctional (superMatrix F) (superMatrix D) l g t))
  apply (LinearMap.continuous_of_finiteDimensional superMatrixChoi).comp
  unfold resetFunctional poissonFunctional
  have ce : Continuous (fun t : ℝ => NormedSpace.exp ℝ ((l*t)•superMatrix F)) :=
    NormedSpace.exp_continuous.comp (by fun_prop)
  exact ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(g*t)))).smul
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(l*t)))).smul ce)).add
    ((by fun_prop : Continuous (fun t : ℝ => 1-Real.exp (-(g*t)))).smul continuous_const)

variable [Nonempty K]

theorem reset_choi_primitive (F : E) (l g : ℝ) (l0 : 0≤l) (g0 : 0<g)
    (fp : (J F).PosSemidef) (fu : F 1=1) (fT : ∀ X,(F X).trace=X.trace) :
    Tendsto (fun t => J (resetMap F depolarizeMap l g t)) atTop (𝓝 (J (depolarizeMap:E))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have exp0 : Tendsto (fun t : ℝ => Real.exp (-(g*t))) atTop (𝓝 0) := by
    have hh := (tendsto_id.const_mul_atTop g0 : Tendsto (fun t : ℝ => g*t) atTop atTop)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)
  let c := 2*(Fintype.card K:ℝ)
  have C0 : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
  have Z : Tendsto (fun t : ℝ => c*Real.exp (-(g*t))) atTop (𝓝 0) := by simpa using C0.mul exp0
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ Z
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t t0
  rw [resetMap_decomposition]
  let w := Real.exp (-(g*t))
  have e : J (w•poissonMap F (l*t)+(1-w)•depolarizeMap) i j-J (depolarizeMap:E) i j=
      (w:ℂ)*(J (poissonMap F (l*t)) i j-J (depolarizeMap:E) i j) := by
    change J ((w:ℂ)•poissonMap F (l*t)+((1-w:ℝ):ℂ)•depolarizeMap) i j-_ =_
    rw [choi_add_linear,choi_smul_linear,choi_smul_linear]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  change ‖J (w•poissonMap F (l*t)+(1-w)•depolarizeMap) i j-J (depolarizeMap:E) i j‖≤_
  rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [mul_comm c]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hP := psd_entry_le_trace _ (poissonMap_cp F fp (l*t) (mul_nonneg l0 t0)) i j
  have hD := psd_entry_le_trace _ (depolarize_choi_rational_ppt : RationalPPTLink (J (depolarizeMap:E))).1 i j
  rw [choi_trace_tp_actual _ (poisson_bistochastic_actual F _ fu fT).2,Complex.natCast_re] at hP
  rw [choi_trace_tp_actual _ (depolarize_bistock_actual (A:=K)).2,Complex.natCast_re] at hD
  exact (norm_sub_le _ _).trans (by dsimp [c]; linarith)

#print axioms reset_choi_continuous
#print axioms reset_choi_primitive
end
end LeanSuite.PPTSlot
