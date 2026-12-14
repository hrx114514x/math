import Suite.PrattResumeShiftedEulerBox

namespace Pratt
open scoped BigOperators Topology Filter
noncomputable section
set_option maxHeartbeats 700000

/-- Lower bound for the actual finite shifted prime product, proved by
    finite boxes and the elementary convergent power majorant. -/
theorem pratt_shifted_prime_product_lower (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (ε : ℝ) (hε : 0<ε) :
    (1+1/ε)⁻¹≤∏ p ∈ S,(1-(p:ℝ)^(-1-ε)) := by
  let r (p : ↥S) := (p.val:ℝ)^(-1-ε)
  have hr (p : ↥S) : 0≤r p := by dsimp [r]; positivity
  have hr' (p : ↥S) : r p<1 := by
    unfold r
    have hp : (1:ℝ)<p.val := by exact_mod_cast (hS p.val p.prop).one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have H := tendsto_finset_prod (Finset.univ : Finset ↥S)
    (fun p _ => (hasSum_geometric_of_lt_one (hr p) (hr' p)).tendsto_sum_nat)
  have H' := le_of_tendsto H (Filter.Eventually.of_forall (pratt_shifted_euler_box S hS ε hε))
  rw [Finset.prod_inv_distrib] at H'
  have Hp : (0:ℝ)<∏ p : ↥S,(1-r p) :=
    Finset.prod_pos (fun p _ => sub_pos.mpr (hr' p))
  have hC : 0<1+1/ε := by positivity
  have Hfin := inv_anti₀ (inv_pos.mpr Hp) H'
  rw [inv_inv] at Hfin
  rw [← Finset.prod_coe_sort S (fun p : ℕ => 1-(p:ℝ)^(-1-ε))]
  exact Hfin

/-- The precise logarithmic reciprocal-prime product lower bound needed
    for the discarded small-prime prefix of the multilinear Pratt sieve.
    No additional asymptotic theorem is assumed. -/
theorem pratt_mertens_prefix_lower (S : Finset ℕ) (N : ℕ) (hN : 2≤N)
    (hS : ∀ p∈S,p.Prime ∧ p≤N) :
    Real.exp (-8)/(1+Real.log (N:ℝ)) ≤ ∏ p ∈ S,(1-1/(p:ℝ)) := by
  let L := Real.log (N:ℝ)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (by omega : 1<N))
  let ε := 1/L
  have hε : 0<ε := by unfold ε; positivity
  have HA := pratt_shifted_prime_product_lower S (fun p hp=>(hS p hp).1) ε hε
  have HB := pratt_euler_shift_product S N hN hS ε hε.le
  change (∏ p ∈ S,(1-(p:ℝ)^(-1-ε))) ≤ _*Real.exp (8*ε*L) at HB
  have hE : 8*ε*L=8 := by unfold ε; field_simp [hL.ne']
  have hI : 1/ε=L := by unfold ε; rw [one_div,one_div,inv_inv]
  rw [hE] at HB
  rw [hI] at HA
  have H := (div_le_iff₀ (Real.exp_pos 8)).mpr (HA.trans HB)
  rw [Real.exp_neg]
  change _ ≤ _
  simpa only [div_eq_mul_inv,mul_comm] using H

#print axioms pratt_mertens_prefix_lower
end
end Pratt
