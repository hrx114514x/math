import Suite.PPTV23MarkovEventuallyEB
import Suite.PPTV23ReversibleNoisySquare
import Suite.PPTV23PSDUniformEntries

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

theorem mixDepolarize_comp_bistoch (F G : L)
    (fu : F 1=1) (gt : ∀ X,(G X).trace=X.trace) (s t : ℝ) :
    (mixDepolarize F s).comp (mixDepolarize G t)=mixDepolarize (F.comp G) (s*t) := by
  unfold mixDepolarize
  simp only [LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,LinearMap.comp_smul,
    depolarize_absorbed F fu,depolarize_absorbs G gt,depolarize_idempotent,smul_smul]
  push_cast
  module

def semigroupReset (S : ℝ→L) (γ t : ℝ) : L := mixDepolarize (S t) (Real.exp (-(γ*t)))

theorem semigroupReset_semigroup (S : ℝ→L) (γ : ℝ)
    (comp : ∀ s t,S (s+t)=(S s).comp (S t))
    (un : ∀ t,S t 1=1) (tr : ∀ t X,(S t X).trace=X.trace) (s t : ℝ) :
    semigroupReset S γ (s+t)=(semigroupReset S γ s).comp (semigroupReset S γ t) := by
  unfold semigroupReset
  rw [mixDepolarize_comp_bistoch (S s) (S t) (un s) (tr t),comp,← Real.exp_add]
  congr 2
  ring

theorem semigroupReset_limit (S : ℝ→L) (γ : ℝ) (gp : 0<γ)
    (tr : ∀ t≥0,∀ X,(S t X).trace=X.trace)
    (sp : ∀ t≥0,(J (S t)).PosSemidef) :
    Tendsto (fun t => J (semigroupReset S γ t)) atTop (𝓝 (J D)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let h (t : ℝ) := J (semigroupReset S γ t) i j
  let d := J D i j
  change Tendsto h atTop (𝓝 d)
  have eb : Tendsto (fun t => Real.exp (-(γ*t))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos gp).mpr tendsto_id))
  have bound (t : ℝ) (tp : 0≤t) :
      ‖h t-d‖ ≤ Real.exp (-(γ*t))*((Fintype.card A:ℝ)+‖d‖) := by
    have e : h t-d=(Real.exp (-(γ*t)):ℂ)*(J (S t) i j-d) := by
      unfold h d semigroupReset mixDepolarize
      simp only [choi_add_linear,choi_smul_linear,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Complex.ofReal_sub,Complex.ofReal_one]
      ring
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply (norm_sub_le _ _).trans
    apply add_le_add_right
    have c := psd_entry_le_trace _ (sp t tp) i j
    rw [choi_trace_tp_actual _ (tr t tp)] at c
    simpa using c
  have cv := eb.mul (tendsto_const_nhds (x:=((Fintype.card A:ℝ)+‖d‖)))
  have h0 : Tendsto (fun t => ‖h t-d‖) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (by filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht; exact bound t ht)
      (by simpa using cv)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h0

#print axioms semigroupReset_semigroup
#print axioms semigroupReset_limit
end
end LeanSuite.PPTSlot
