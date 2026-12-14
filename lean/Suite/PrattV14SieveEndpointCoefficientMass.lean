import Suite.PrattV14SieveFourierGrouped
import Suite.PrattV14SieveCoefficientBound
import Suite.PrattV14MomentIndependentGain

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

def sieveFrequencyAbsoluteMass (M : Finset ℕ) (r : ℕ) [NeZero r] : ℝ :=
  ∑ a∈(Finset.range r).filter (fun a=>a.Coprime r),
    ‖∑ m∈M,ZMod.stdAddChar ((a:ZMod r)*(m:ZMod r))‖

/-- Actual coefficient mass at each positive conductor, with the factor
    r removed by the exact harmonic coefficient bound. This is the
    source bound used before summing the period endpoint remainder. -/
theorem sieveFrequencyAbsoluteMass_le {I : Type*} [Fintype I] [DecidableEq I]
    {B : I→Finset ℕ} {K : I→ℕ} (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j, i≠j → Disjoint (B i) (B j))
    (M : Finset ℕ) (Z r : ℕ) [NeZero r]
    (hZ : ∀ u : UpperSieveChoices B K, upperSieveDenominator u≤Z) (hR : r≤Z) :
    ‖sieveConductorCoefficient (B:=B) (K:=K) r‖*sieveFrequencyAbsoluteMass M r ≤
      (M.card:ℝ)*(1+Real.log (Z/r:ℕ)) := by
  classical
  have hr := Nat.pos_of_ne_zero (NeZero.ne r)
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  let A := (Finset.range r).filter (fun a=>a.Coprime r)
  have HA : A.card≤r := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have HS : sieveFrequencyAbsoluteMass M r≤(r:ℝ)*(M.card:ℝ) := by
    unfold sieveFrequencyAbsoluteMass
    calc
      _ ≤ ∑ _a∈A,(M.card:ℝ) := Finset.sum_le_sum (fun a _=>unweighted_fourier_trivial r M (a:ZMod r))
      _ = (A.card:ℝ)*(M.card:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast HA) (by positivity)
  have HB := sieveConductorCoefficient_harmonic hP hB Z r hr hZ hR
  calc
    _ ≤ ‖sieveConductorCoefficient (B:=B) (K:=K) r‖*((r:ℝ)*(M.card:ℝ)) :=
      mul_le_mul_of_nonneg_left HS (norm_nonneg _)
    _ ≤ ((r:ℝ)⁻¹*(1+Real.log (Z/r:ℕ)))*((r:ℝ)*(M.card:ℝ)) :=
      mul_le_mul_of_nonneg_right HB (by positivity)
    _ = _ := by field_simp [hp.ne']; ring

#print axioms sieveFrequencyAbsoluteMass_le
end
end Pratt
