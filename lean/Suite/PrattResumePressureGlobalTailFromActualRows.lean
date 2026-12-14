import Suite.PrattResumePressureLowTerminals

namespace Pratt
open scoped BigOperators Classical
open Filter
noncomputable section

def prattCriticalHighStartMass (X Y h : ℕ) (σ : ℝ) : ℝ :=
  ∑ p∈(Finset.Icc 2 X).filter (fun p=>prattCriticalHighStart Y h p),
    prattCriticalMomentTerm 0 σ p

/-- Whole actual prime tail assembled at cutoffs, with only the
free-start and genuine suffix path estimates left as analytic inputs.
The below-threshold terminal destinations and the late lower vertices
both use the actual λ_A cutoff mass. -/
theorem pratt_critical_global_tail_from_actual_rows (a A ξ t s σ : ℝ)
    (M G : ℕ→ℝ) (hM : ∀ h,0≤M h) (hσ : 1<σ) (ha : 0<A)
    (hAA : a<A) (hξ : 0<ξ) (hs : 0≤s) (hts : t≤s)
    (htξ : t≤(1-ξ)*s) (ht : (t:EReal)<prattCriticalLambda A)
    (HG : ∀ᶠ h : ℕ in atTop, ∀ X : ℕ,
      prattCriticalHighStartMass X (prattCriticalSeedCutoff a h) h σ≤G h)
    (HB : ∀ᶠ h : ℕ in atTop, ∀ X : ℕ, ∀ j∈Finset.range h,
      ∀ r∈prattCriticalEarlySeeds (prattCriticalSeedCutoff a h) j,
      prattCriticalSuffixMass X (prattCriticalSeedCutoff a h) (h-j) r σ≤
        (M h*Real.exp (-(s*((h:ℝ)-j))))*(1/(r:ℝ))) :
    ∀ᶠ h : ℕ in atTop,
      prattCriticalTailMass σ h ≤
      G h+(((Real.log (2:ℝ))^σ)⁻¹+(h:ℝ)*(M h*(1+(h:ℝ)^a)))*Real.exp (-(t*h)) := by
  filter_upwards [HG,HB,pratt_critical_cross_suffix_budget a A ξ t s σ ha hAA hξ hs hts htξ ht,
    prattCriticalSeedMass_eventual_exp_bound A t ht,eventually_ge_atTop (1:ℕ)] with h hG hB hC hS hh
  apply prattCriticalTailMass_of_uniform_finite_bound h σ _ hσ
  intro X
  let Y := prattCriticalSeedCutoff a h
  have hr : (1:ℝ)≤h := by exact_mod_cast hh
  have hcut : Y≤prattCriticalSeedCutoff A h :=
    Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hr hAA.le))
  let C := ((Real.log (2:ℝ))^σ)⁻¹
  have log2p : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have C0 : 0≤C := inv_nonneg.mpr (Real.rpow_nonneg log2p.le _)
  have h1 := (pratt_critical_low_terminal_mass_le X Y h A σ (by linarith) hcut).trans
    (mul_le_mul_of_nonneg_left hS C0)
  have h2 := hG X
  have h3 := hC X (M h) (hM h) (hB X)
  have L : ∑ p∈Finset.Icc 2 X,prattCriticalTailTerm σ h p≤
      prattCriticalLowTerminalMass X Y h σ+prattCriticalHighStartMass X Y h σ+
        prattCriticalCrossMass X Y h σ :=
    pratt_critical_finite_cut_ledger X Y h σ
  refine L.trans ?_
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by
    change C*Real.exp (-(t*(h:ℝ)))+G h+(h:ℝ)*(M h*(1+(h:ℝ)^a)*Real.exp (-(t*h))) =
      G h+(C+(h:ℝ)*(M h*(1+(h:ℝ)^a)))*Real.exp (-(t*h))
    ring)

#print axioms pratt_critical_global_tail_from_actual_rows
end
end Pratt
