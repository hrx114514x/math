import Suite.PrattResumePressureCriticalSeedMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

namespace Pratt
open Filter
noncomputable section

/-- The source uses minus-log zero = +∞. A real-valued Lean log
would give the wrong convention at empty seed sets. -/
def prattCriticalRate (A : ℝ) (h : ℕ) : EReal :=
  if prattCriticalSeedMass A h=0 then ⊤
  else ((-(Real.log (prattCriticalSeedMass A h))/(h:ℝ):ℝ):EReal)

def prattCriticalLambda (A : ℝ) : EReal :=
  liminf (prattCriticalRate A) atTop

theorem prattCriticalRate_single (A a : ℝ) (p : ℕ)
    (hp : p.Prime) (ha : 0<a) (hh : 0<height p)
    (hc : Real.log (p:ℝ)≤(height p:ℝ)^A) (hx : a*Real.log (p:ℝ)≤height p) :
    prattCriticalRate A (height p)≤((1/a:ℝ):EReal) := by
  have H := prattCriticalSeedMass_single A (height p) p hp le_rfl hc
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hj : 0<prattCriticalSeedMass A (height p) := (one_div_pos.mpr pp).trans_le H
  unfold prattCriticalRate
  rw [if_neg hj.ne']
  exact_mod_cast prattCriticalSeedMass_log_single A a p hp ha hh hc hx

/-- If arbitrarily large primes have height at least a times their
logarithm, then the manuscript's actual cutoff pressure ≤1/a for
every fixed exponent A>1, with no progression input. -/
theorem pratt_critical_lambda_exceptional_primes (A a : ℝ) (hA : 1<A) (ha : 0<a)
    (H : ∀ N : ℕ, ∃ p≥N, p.Prime ∧ a*Real.log (p:ℝ)≤height p) :
    prattCriticalLambda A≤((1/a:ℝ):EReal) := by
  have hz : ∀ᶠ y : ℝ in atTop, 1/a≤y^(A-1) :=
    (tendsto_rpow_atTop (sub_pos.mpr hA)).eventually_ge_atTop _
  obtain ⟨K,hK⟩ := eventually_atTop.mp hz
  apply liminf_le_of_frequently_le'
  apply frequently_atTop.mpr
  intro n
  let J : ℝ := max K (max 1 (n:ℝ))
  let N := ⌈Real.exp (J/a)⌉₊
  obtain ⟨p,hp,hprime,hh⟩ := H N
  have ep : Real.exp (J/a)≤(p:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have e := Real.log_le_log (Real.exp_pos _) ep
  rw [Real.log_exp] at e
  have Jbelow : J≤(height p:ℝ) := by
    have a' := (div_le_iff₀ ha).mp e
    linarith
  have hlo : (1:ℝ)≤height p :=
    (le_max_left (1:ℝ) (n:ℝ)).trans ((le_max_right K _).trans Jbelow)
  have hp0 : 0<(height p:ℝ) := by linarith
  have nh : n≤height p := by
    exact_mod_cast (le_max_right (1:ℝ) (n:ℝ)).trans ((le_max_right K _).trans Jbelow)
  have KL : K≤(height p:ℝ) := le_trans (le_max_left K _) Jbelow
  have hr := mul_le_mul_of_nonneg_left (hK _ KL) hp0.le
  have eprod : (height p:ℝ)*(height p:ℝ)^(A-1)=(height p:ℝ)^A := by
    calc
      _=(height p:ℝ)^(1:ℝ)*(height p:ℝ)^(A-1) := by rw [Real.rpow_one]
      _=(height p:ℝ)^(1+(A-1)) := (Real.rpow_add hp0 _ _).symm
      _=_ := by ring_nf
  rw [eprod] at hr
  have hb : Real.log (p:ℝ)≤(height p:ℝ)/a :=
    (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hh)
  have hbc : Real.log (p:ℝ)≤(height p:ℝ)^A := hb.trans (by simpa [div_eq_mul_inv] using hr)
  exact ⟨height p,nh,prattCriticalRate_single A a p hprime ha (by exact_mod_cast hp0) hbc hh⟩

#print axioms pratt_critical_lambda_exceptional_primes
end
end Pratt
