import Suite.PrattResumePressureLocalMass
import Suite.PrattResumePressureExactVariational

namespace Pratt
open scoped BigOperators
noncomputable section

def prattCriticalSeedCutoff (A : ℝ) (h : ℕ) : ℕ :=
  ⌊Real.exp ((h:ℝ)^A)⌋₊

def prattCriticalSeedSet (A : ℝ) (h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 (prattCriticalSeedCutoff A h)).filter
    (fun p=>p.Prime ∧ h≤height p)

/-- The original harmonic pressure seed mass; cutoff and genuine height
are evaluated at the same actual primes. -/
def prattCriticalSeedMass (A : ℝ) (h : ℕ) : ℝ :=
  ∑ p∈prattCriticalSeedSet A h,1/(p:ℝ)

theorem prattCriticalSeedMass_mono (h : ℕ) (hh : 1≤h)
    (A B : ℝ) (e : A≤B) :
    prattCriticalSeedMass A h≤prattCriticalSeedMass B h := by
  classical
  have en : (1:ℝ)≤h := by exact_mod_cast hh
  have E : prattCriticalSeedCutoff A h≤prattCriticalSeedCutoff B h :=
    Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le en e))
  unfold prattCriticalSeedMass
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>by positivity)
  intro p hp
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans E⟩,
     (Finset.mem_filter.mp hp).2⟩

theorem prattCriticalSeedMass_single (A : ℝ) (h p : ℕ)
    (hp : p.Prime) (hle : h≤height p) (hc : Real.log (p:ℝ)≤(h:ℝ)^A) :
    1/(p:ℝ)≤prattCriticalSeedMass A h := by
  classical
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have pe := Real.exp_le_exp.mpr hc
  rw [Real.exp_log pp] at pe
  have pm : p≤prattCriticalSeedCutoff A h :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mpr pe
  have he : p∈prattCriticalSeedSet A h :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,pm⟩,hp,hle⟩
  unfold prattCriticalSeedMass
  exact Finset.single_le_sum (f:=fun q : ℕ=>1/(q:ℝ)) (fun q _=>by positivity) he

/-- Pointwise input to the paper's exceptional-prime upper bound on
the critical exponent. The asymptotic rate formula is not used. -/
theorem prattCriticalSeedMass_log_single (A a : ℝ) (p : ℕ)
    (hp : p.Prime) (ha : 0<a) (hh : 0<height p)
    (hc : Real.log (p:ℝ)≤(height p:ℝ)^A) (hx : a*Real.log (p:ℝ)≤height p) :
    -(Real.log (prattCriticalSeedMass A (height p)))/(height p:ℝ)≤1/a := by
  have H := prattCriticalSeedMass_single A (height p) p hp le_rfl hc
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have H' := Real.log_le_log (one_div_pos.mpr pp) H
  rw [Real.log_div one_ne_zero pp.ne',Real.log_one,zero_sub] at H'
  have hn : 0<(height p:ℝ) := by exact_mod_cast hh
  exact (div_le_div_of_nonneg_right (neg_le_neg H') hn.le).trans
    ((div_le_div_iff₀ hn ha).mpr (by simpa [mul_comm] using hx))

#print axioms prattCriticalSeedMass_single
#print axioms prattCriticalSeedMass_log_single
end
end Pratt
