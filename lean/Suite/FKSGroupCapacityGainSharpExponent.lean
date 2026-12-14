import Suite.FKSGroupCapacityGainSharpCeiling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-- An explicit unbounded-rank obstruction: for every positive c and
real exponent s<3, every sufficiently large actual plane, enlarged at
one private point, refutes a uniform relative gain c/rank^s. This leaves
only the independent existence of arbitrarily large plane witnesses. -/
theorem enlarged_plane_exponent_obstruction (c s : ℝ) (hc : 0<c) (hs : s<3) :
    ∃ K : ℕ,
      ∀ (V E : Type) [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
        (ed : E→Finset V) (x : E→ℝ) (S : SupportedPlane ed x),
        K≤S.k → ∀ special (p : Finset E→ℝ),Law (enlargePlaneLine ed special) p →
        ¬(∀ e, (1+c/((enlargePlaneLine ed special e).card:ℝ)^s)*
          (discount (enlargePlaneLine ed special e).card*x e)≤marginal p e) := by
  classical
  let t := max s 0
  have ht0 : 0≤t := le_max_right _ _
  have hst : s≤t := le_max_left _ _
  have ht3 : t<3 := max_lt hs (by norm_num)
  let d : ℝ := 3-t
  have hd : 0<d := sub_pos.mpr ht3
  let M : ℝ := 4*(2:ℝ)^t/c
  have hM : 0<M := by dsimp [M]; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (M^d⁻¹)
  refine ⟨K,?_⟩
  intro V E _ _ _ _ ed x S hKS special p hp hGain
  let k : ℝ := S.k
  have hk2 : 2 ≤ k := by change (2:ℝ)≤(S.k:ℝ); exact_mod_cast S.two_le
  have hk : 0<k := by linarith only [hk2]
  have hCross₀ : M^d⁻¹<k := hK.trans_le (by change (K:ℝ)≤(S.k:ℝ); exact_mod_cast hKS)
  have hCross : M<k^d := by
    have H := Real.rpow_lt_rpow (show 0≤M^d⁻¹ by positivity) hCross₀ hd
    rwa [Real.rpow_inv_rpow hM.le hd.ne'] at H
  let δ := c/((2*k)^t)
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hEvery (e : E) : (1+δ)*(discount (enlargePlaneLine ed special e).card*x e)≤marginal p e := by
    let i : ℝ := (enlargePlaneLine ed special e).card
    have hirank : k ≤ i ∧ i ≤ k+1 := by
      change (S.k:ℝ)≤((enlargePlaneLine ed special e).card:ℝ) ∧
        ((enlargePlaneLine ed special e).card:ℝ)≤(S.k:ℝ)+1
      rw [enlargePlaneLine_rank,S.rank_exact,Nat.cast_add]
      split <;> norm_num
    have hi1 : 1 ≤ i := by linarith only [hk2,hirank.1]
    have hiPos : 0 < i := by linarith only [hi1]
    have hPow : i^s≤(2*k)^t :=
      (Real.rpow_le_rpow_of_exponent_le hi1 hst).trans
        (Real.rpow_le_rpow hiPos.le (by linarith only [hirank.2,hk2]) ht0)
    have hδ' : δ≤c / i^s := div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hiPos s) hPow
    have hφ : 0≤discount (enlargePlaneLine ed special e).card*x e := by
      apply mul_nonneg
      · have HF : 1≤(enlargePlaneLine ed special e).card := by have H : (1:ℝ)≤((enlargePlaneLine ed special e).card:ℝ) := hi1; exact_mod_cast H
        exact (div_pos one_pos (rankFactor_pos HF)).le
      · rw [S.weight_exact]
        exact div_nonneg one_pos.le (by have H : (0:ℝ)≤(S.k:ℝ) := hk.le; exact H)
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hδ' 1) hφ).trans (hGain e)
  have H := enlarged_plane_uniform_relative_gain_ceiling ed x S special p hp δ hδ hEvery
  change c/(2*k)^t≤4/k^3 at H
  have Hprod := (div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) t) (pow_pos hk 3)).mp H
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hk.le] at Hprod
  have Hpow : k^d*k^t=k^(3:ℕ) := by
    rw [← Real.rpow_add hk, show d+t=(3:ℝ) by dsimp [d]; ring]
    exact_mod_cast Real.rpow_natCast k 3
  rw [← Hpow] at Hprod
  have Hcancel : c*k^d≤4*(2:ℝ)^t := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hk t)
    simpa only [← mul_assoc] using Hprod
  have HKM : k^d≤M := by
    apply (le_div_iff₀ hc).mpr
    rwa [mul_comm]
  exact (not_le_of_gt hCross) HKM

#print axioms enlarged_plane_exponent_obstruction
end
end FKS
