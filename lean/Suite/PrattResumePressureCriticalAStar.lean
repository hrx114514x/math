import Suite.PrattResumePressureCriticalLambdaAOptimize
import Suite.PrattResumePressureCriticalAbscissa

namespace Pratt
open Filter
noncomputable section
set_option maxHeartbeats 1900000

def prattCriticalPrimeFilter : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

def prattCriticalPrimeRatio (p : ℕ) : EReal :=
  if height p=0 then ⊤ else ((Real.log (p:ℝ)/(height p:ℝ):ℝ):EReal)

def prattCriticalAStar : EReal := liminf prattCriticalPrimeRatio prattCriticalPrimeFilter

theorem pratt_critical_aStar_ge_log_two : ((Real.log 2:ℝ):EReal)≤prattCriticalAStar := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  apply eventually_inf_principal.mpr
  exact Eventually.of_forall (fun p pp=>by
    change p.Prime at pp
    by_cases H : height p=0
    · simp [prattCriticalPrimeRatio,H]
    have hP : 0<(height p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero H
    have E := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^height p)
      (show (2:ℝ)^height p≤p by exact_mod_cast (pow_height_lt p pp).le)
    rw [Real.log_pow] at E
    rw [prattCriticalPrimeRatio,if_neg H]
    exact_mod_cast (le_div_iff₀ hP).mpr (by simpa only [mul_comm] using E))

theorem pratt_critical_eventual_log_height_of_lt_aStar (b : ℝ)
    (hb : (b:EReal)<prattCriticalAStar) :
    ∀ᶠ p : ℕ in atTop,p.Prime→b*(height p:ℝ)≤Real.log (p:ℝ) := by
  have E := eventually_inf_principal.mp (eventually_lt_of_lt_liminf hb (by isBoundedDefault))
  filter_upwards [E] with p h pP
  by_cases H : height p=0
  · simpa [H] using (Real.log_nonneg (show (1:ℝ)≤(p:ℝ) by exact_mod_cast pP.one_lt.le))
  have hP : 0<(height p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero H
  have E := h pP
  rw [prattCriticalPrimeRatio,if_neg H] at E
  exact ((lt_div_iff₀ hP).mp (EReal.coe_lt_coe_iff.mp E)).le

/-- Original unconditional upper direction, with the actual all-prime
ratio liminf and the manuscript's +∞ convention at height zero. -/
theorem pratt_critical_lambdaA_le_aStar (A : ℝ) (hA : 1<A) :
    prattCriticalLambda A≤prattCriticalAStar := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro x hx
  cases x using EReal.rec with
  | bot => exact (not_lt_of_ge bot_le hx).elim
  | top => exact le_top
  | coe a =>
    have ha : 0<a := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans
      (EReal.coe_lt_coe_iff.mp (pratt_critical_aStar_ge_log_two.trans_lt hx))
    have F := frequently_lt_of_liminf_lt (by isBoundedDefault) hx
    have H (N : ℕ) : ∃ p≥N,p.Prime ∧ (1/a)*(Real.log (p:ℝ))≤height p := by
      by_contra! no
      apply F
      apply eventually_inf_principal.mpr
      filter_upwards [eventually_ge_atTop N] with p hN hp hfalse
      have hNo := no p hN hp
      by_cases hH : height p=0
      · simpa [prattCriticalPrimeRatio,hH] using hfalse
      · rw [prattCriticalPrimeRatio,if_neg hH] at hfalse
        have hP : 0<(height p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH
        have E := (div_lt_iff₀ hP).mp (EReal.coe_lt_coe_iff.mp hfalse)
        have B : (1/a)*(Real.log (p:ℝ))≤(height p:ℝ) := by
          rw [one_div,mul_comm,←div_eq_mul_inv]
          exact (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using E.le)
        exact (not_lt_of_ge B) hNo
    have B := pratt_critical_lambda_exceptional_primes A (1/a) hA (one_div_pos.mpr ha) H
    simpa using B

theorem pratt_critical_moment_boundary_le_aStar :
    prattExponentialMomentBoundary≤prattCriticalAStar :=
  (prattExponentialMomentBoundary_le_lambda 2).trans (pratt_critical_lambdaA_le_aStar 2 (by norm_num))

/-- The original Uρ lower endpoint in its exact quantified form:
if b lies below a*, all lower rates than ρb occur at some A>1.
No equality to the exponential-moment abscissa is assumed here. -/
theorem pratt_critical_seed_rate_near_rho_aStar {ρ : ℝ}
    (U : PrattCriticalGrowingTupleURho ρ) (hρ : 0<ρ)
    (a b : ℝ) (hb : 0<b) (hB : (b:EReal)<prattCriticalAStar) (ha : a<ρ*b) :
    ∃ A>1,(a:EReal)≤prattCriticalLambda A :=
  pratt_critical_lambdaA_approach_rho_b U hρ a b hb ha (pratt_critical_eventual_log_height_of_lt_aStar b hB)

/-- Explicit final identification seam: the only extra premise in
returning from the seed pressure to the actual moment abscissa is
the source's separate theorem λ_A=λ for all A>1. -/
theorem pratt_critical_moment_rate_near_rho_aStar {ρ : ℝ}
    (U : PrattCriticalGrowingTupleURho ρ) (hρ : 0<ρ)
    (Hident : ∀ A>1,prattCriticalLambda A=prattExponentialMomentBoundary)
    (a b : ℝ) (hb : 0<b) (hB : (b:EReal)<prattCriticalAStar) (ha : a<ρ*b) :
    (a:EReal)≤prattExponentialMomentBoundary := by
  obtain ⟨A,hA,F⟩ := pratt_critical_seed_rate_near_rho_aStar U hρ a b hb hB ha
  simpa only [Hident A hA] using F

#print axioms pratt_critical_moment_rate_near_rho_aStar
#print axioms pratt_critical_moment_boundary_le_aStar
#print axioms pratt_critical_seed_rate_near_rho_aStar
end
end Pratt
