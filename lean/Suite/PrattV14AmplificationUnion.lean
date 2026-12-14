import Suite.PrattV14PrimeAmplification
import Mathlib.Analysis.SpecificLimits.Normed

namespace Pratt
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 650000

/-- The manuscript's union over choices. It applies equally when the
    family of sets varies with all auxiliary parameters, and its growth
    is merely bounded by a geometric rate in the amplification depth. -/
theorem primeAmplification_union_bound (F : Finset (Finset ℕ)) (N k : ℕ) (C R : ℝ)
    (hC : 0≤C) (hR : 0≤R) (hF : (F.card:ℝ)≤R^k)
    (hP : ∀ P∈F,∀ p∈P,p.Prime) (hW : ∀ P∈F, (∑ p∈P, 1/(p:ℝ))≤C) :
    ((F.biUnion (fun P=>primeAmplificationBad P N k)).card:ℝ) ≤
      (N:ℝ)*(R*C)^k/(k.factorial:ℝ) := by
  classical
  have H (P : Finset ℕ) (hPF : P∈F) :
      ((primeAmplificationBad P N k).card:ℝ) ≤
        (N:ℝ)*C^k/(k.factorial:ℝ) := by
    apply (primeAmplification_exact P (hP P hPF) N k).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) (hW P hPF) _
  calc
    _ ≤ ∑ P∈F,((primeAmplificationBad P N k).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _P∈F,((N:ℝ)*C^k/(k.factorial:ℝ)) := Finset.sum_le_sum H
    _ = (F.card:ℝ)*((N:ℝ)*C^k/(k.factorial:ℝ)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ R^k*((N:ℝ)*C^k/(k.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem factorial_amplification_beats_geometric (C R : ℝ) :
    Filter.Tendsto (fun k : ℕ => (R*C)^k/(k.factorial:ℝ)) Filter.atTop (𝓝 0) :=
  (Real.summable_pow_div_factorial (R*C)).tendsto_atTop_zero

/-- Exact finite bound plus vanishing relative exceptional density for
    a geometric-size family at k→∞ and arbitrary positive cutoffs. -/
theorem primeAmplification_union_ratio_tendsto (F : ℕ→Finset (Finset ℕ)) (N : ℕ→ℕ)
    (C R : ℝ) (hC : 0≤C) (hR : 0≤R) (hN : ∀ k,0<N k) (hF : ∀ k,(F k).card≤R^k)
    (hP : ∀ k P, P∈F k → ∀ p∈P,p.Prime)
    (hW : ∀ k P,P∈F k → (∑ p∈P,1/(p:ℝ))≤C) :
    Filter.Tendsto (fun k => (((F k).biUnion (fun P=>primeAmplificationBad P (N k) k)).card:ℝ)/(N k:ℝ))
      Filter.atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (factorial_amplification_beats_geometric C R)
  · exact Filter.Eventually.of_forall (fun k => by positivity)
  · apply Filter.Eventually.of_forall
    intro k
    apply (div_le_iff₀ (show 0<(N k:ℝ) by exact_mod_cast hN k)).mpr
    have H := primeAmplification_union_bound (F k) (N k) k C R hC hR (hF k) (hP k) (hW k)
    convert H using 1 <;> ring

#print axioms primeAmplification_union_bound
#print axioms primeAmplification_union_ratio_tendsto
end
end Pratt
