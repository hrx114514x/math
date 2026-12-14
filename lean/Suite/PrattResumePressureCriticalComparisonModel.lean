import Suite.PrattResumePressureCriticalAbscissa
import Mathlib.Analysis.SpecificLimits.Normed

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1700000

/-! This is a weighted-height model only. Its index, height, and
mass are not primes or Pratt paths. The purpose is to separate an
identity of definitions from the source's needed arithmetic proof. -/

def pressureToySeedMass (A : ℝ) (h : ℕ) : ℝ :=
  ∑' n : ℕ, if h≤n^2 ∧ Real.exp (n:ℝ)≤(h:ℝ)^A then Real.exp (-(n:ℝ)) else 0

def pressureToySeedLambda (A : ℝ) : EReal :=
  liminf (fun h : ℕ=>if pressureToySeedMass A h=0 then ⊤ else
    ((-Real.log (pressureToySeedMass A h)/(h:ℝ):ℝ):EReal)) atTop

def pressureToyMomentTerm (t σ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (t*(n:ℝ)^2-(σ+1)*(n:ℝ))

def pressureToyMomentLambda : EReal :=
  sSup ((fun t : ℝ => (t:EReal)) ''
    {t : ℝ | 0≤t ∧ ∃ σ>0,Summable (pressureToyMomentTerm t σ)})

theorem pressure_toy_seed_mass_eventual_zero (A : ℝ) (hA : 0<A) :
    ∀ᶠ h : ℕ in atTop,pressureToySeedMass A h=0 := by
  have c : 0<1/(2*A) := by positivity
  have E := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound c
  filter_upwards [(show Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually E,eventually_ge_atTop (1:ℕ)] with h hE hh
  unfold pressureToySeedMass
  have hp : 0<(h:ℝ) := by exact_mod_cast (by omega : 0<h)
  have hl : 0≤Real.log (h:ℝ) := Real.log_nonneg (by exact_mod_cast hh)
  change ‖Real.log (h:ℝ)‖≤1/(2*A)*‖(h:ℝ)^(1/2:ℝ)‖ at hE
  rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hE
  have H (n : ℕ) : ¬(h≤n^2 ∧ Real.exp (n:ℝ)≤(h:ℝ)^A) := by
    rintro ⟨F,G⟩
    have R := Real.log_le_log (Real.exp_pos _) G
    rw [Real.log_exp,Real.log_rpow hp] at R
    have B := mul_le_mul_of_nonneg_left hE hA.le
    have K : A*(1/(2*A)*((h:ℝ)^(1/2:ℝ)))=((h:ℝ)^(1/2:ℝ))/2 := by
      field_simp
      <;> ring
    rw [K] at B
    have D : (n:ℝ)^2≤(((h:ℝ)^(1/2:ℝ))/2)^2 :=
      pow_le_pow_left₀ (by positivity) (R.trans B) _
    have SQ : ((h:ℝ)^(1/2:ℝ))^2=(h:ℝ) := by
      rw [←Real.sqrt_eq_rpow,Real.sq_sqrt hp.le]
    rw [div_pow,SQ] at D
    have N : (h:ℝ)≤(n:ℝ)^2 := by exact_mod_cast F
    nlinarith only [D,N,hp]
  simp [H]

theorem pressure_toy_seed_lambda_top (A : ℝ) (hA : 0<A) :
    pressureToySeedLambda A=⊤ := by
  apply top_unique
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [pressure_toy_seed_mass_eventual_zero A hA] with h hh
  simp [hh]

theorem pressure_toy_moment_diverges (t σ : ℝ) (ht : 0<t) :
    ¬Summable (pressureToyMomentTerm t σ) := by
  intro H
  have E : ∀ᶠ n : ℕ in atTop, 1≤pressureToyMomentTerm t σ n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((σ+1)/t)] with n Hn
    unfold pressureToyMomentTerm
    apply Real.one_le_exp
    have F := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp Hn) (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith only [F]
  have L := H.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have T : ∀ᶠ n : ℕ in atTop, False := (E.and L).mono (fun n h=>(not_lt_of_ge h.1) h.2)
  exact T.exists.choose_spec

theorem pressure_toy_moment_lambda_zero : pressureToyMomentLambda=0 := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨t,⟨ht,σ,hσ,H⟩,rfl⟩
    change (t:EReal)≤(0:ℝ)
    exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h=>pressure_toy_moment_diverges t σ h H)
  · have H : Summable (pressureToyMomentTerm 0 1) := by
      have Hsum : Summable (fun n : ℕ=>Real.exp (-2)^n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
      apply Hsum.congr
      intro n
      rw [←Real.exp_nat_mul]
      unfold pressureToyMomentTerm
      congr 1 <;> ring
    exact le_sSup ⟨0,⟨le_rfl,1,by norm_num,H⟩,by simp⟩

#print axioms pressure_toy_seed_lambda_top
#print axioms pressure_toy_moment_lambda_zero
end
end Pratt
