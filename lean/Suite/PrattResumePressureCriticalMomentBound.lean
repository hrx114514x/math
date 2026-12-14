import Suite.PrattResumePressureCriticalExceptionalPrimes
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open scoped BigOperators
open Filter
noncomputable section

def prattCriticalMomentTerm (t σ : ℝ) (p : ℕ) : ℝ := by
  classical
  exact if p.Prime then Real.exp (t*height p)/((p:ℝ)*(Real.log (p:ℝ))^σ) else 0

def prattCriticalMoment (t σ : ℝ) : ℝ :=
  ∑' p,prattCriticalMomentTerm t σ p

theorem prattCriticalMomentTerm_nonneg (t σ : ℝ) (p : ℕ) :
    0≤prattCriticalMomentTerm t σ p := by
  unfold prattCriticalMomentTerm
  split
  · rename_i h
    have he : (1:ℝ)<p := by exact_mod_cast h.one_lt
    have hl := Real.log_pos he
    positivity
  · exact le_rfl

/-- The moment-to-seed direction of the actual critical exponent
criterion, first as an exact inequality at every integer height. -/
theorem prattCriticalSeedMass_le_moment (A t σ : ℝ) (h : ℕ) (_h1 : 1≤h)
    (ht : 0≤t) (hσ : 0≤σ) (hs : Summable (prattCriticalMomentTerm t σ)) :
    prattCriticalSeedMass A h≤
      (Real.exp (-(t*h))*((h:ℝ)^A)^σ)*prattCriticalMoment t σ := by
  classical
  let K : ℝ := Real.exp (-(t*h))*((h:ℝ)^A)^σ
  have hK : 0≤K := by dsimp [K]; positivity
  unfold prattCriticalSeedMass
  calc
    _ ≤ ∑ p∈prattCriticalSeedSet A h, K*prattCriticalMomentTerm t σ p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hi,hp',hh⟩ := Finset.mem_filter.mp hp
      have h2 : (1:ℝ)<p := by exact_mod_cast hp'.one_lt
      have hp0 : 0<(p:ℝ) := by linarith
      have hl := Real.log_pos h2
      have hd : 0<(Real.log (p:ℝ))^σ := Real.rpow_pos_of_pos hl _
      have hb : (p:ℝ)≤Real.exp ((h:ℝ)^A) :=
        (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hi).2
      have hb' := Real.log_le_log hp0 hb
      rw [Real.log_exp] at hb'
      have hPow := Real.rpow_le_rpow hl.le hb' hσ
      have hmul : (Real.log (p:ℝ))^σ≤K*Real.exp (t*height p) := by
        refine hPow.trans ?_
        calc
          _=K*Real.exp (t*h) := by
            dsimp [K]
            rw [Real.exp_neg]
            field_simp
          _≤K*Real.exp (t*height p) := by
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) ht)) hK
      rw [prattCriticalMomentTerm,if_pos hp']
      calc
        _ = (Real.log (p:ℝ))^σ/((p:ℝ)*(Real.log (p:ℝ))^σ) := by field_simp [hd.ne']
        _ ≤ (K*Real.exp (t*height p))/((p:ℝ)*(Real.log (p:ℝ))^σ) :=
          div_le_div_of_nonneg_right hmul (by positivity)
        _ = _ := mul_div_assoc _ _ _
    _ = K*∑ p∈prattCriticalSeedSet A h,prattCriticalMomentTerm t σ p := (Finset.mul_sum _ _ _).symm
    _ ≤ K*prattCriticalMoment t σ := by
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun p _=>prattCriticalMomentTerm_nonneg t σ p)) hK

#print axioms prattCriticalSeedMass_le_moment
end
end Pratt
