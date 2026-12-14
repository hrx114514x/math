import Suite.PrattResumeTwoStepResidues
import Suite.Pratt

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Euler factor inflation in the local two-form sieve is caused exactly by
    primes dividing the next multiplier, and is bounded by h/φ(h).
    The sieve primes 2 and the initial label have already been omitted. -/
theorem pratt_two_step_euler_density (S : Finset ℕ) (h : ℕ) (hh : 0 < h)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    (∏ p ∈ S, ((1:ℝ)-(if p ∣ h then 1 else 2)/(p:ℝ))) ≤
      (∏ p ∈ S, ((1:ℝ)-1/(p:ℝ)))^2*((h:ℝ)/(h.totient:ℝ)) := by
  classical
  let d (p : ℕ) : ℝ := 1-1/(p:ℝ)
  let c (p : ℕ) : ℝ := if p ∣ h then (d p)⁻¹ else 1
  have hd (p : ℕ) (hp : p ∈ S) : 0<d p := by
    have p3 : (3:ℝ) ≤ p := by exact_mod_cast (hS p hp).2
    have hpR : (0:ℝ)<p := by linarith
    unfold d
    rw [sub_pos,div_lt_iff₀ hpR]
    linarith
  have hcrit :
      (∏ p ∈ S, ((1:ℝ)-(if p ∣ h then 1 else 2)/(p:ℝ))) ≤
        ∏ p ∈ S, (d p)^2*c p := by
    apply Finset.prod_le_prod
    · intro p hp
      have p3 : (3:ℝ) ≤ p := by exact_mod_cast (hS p hp).2
      have hpR : (0:ℝ)<p := by linarith
      rw [sub_nonneg,div_le_iff₀ hpR]
      split <;> linarith
    · intro p hp
      by_cases HD : p ∣ h
      · simp only [c,HD,if_true]
        change d p≤d p^2*(d p)⁻¹
        rw [pow_two,mul_assoc,mul_inv_cancel₀ (hd p hp).ne',mul_one]
      · simp only [c,HD,if_false,mul_one,d]
        rw [show (2:ℝ)/(p:ℝ)=2*(1/(p:ℝ)) by ring]
        nlinarith [sq_nonneg (1/(p:ℝ))]
  have hc :
      (∏ p ∈ S,c p) ≤ ∏ p ∈ h.primeFactors,(d p)⁻¹ := by
    dsimp only [c]
    rw [← Finset.prod_filter]
    have hSub : S.filter (fun p => p ∣ h) ⊆ h.primeFactors := by
      intro p hp
      obtain ⟨hpS,hpd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(hS p hpS).1,hpd,hh.ne'⟩
    have Hfac (p : ℕ) (hp : p ∈ h.primeFactors) : 1 ≤ (d p)⁻¹ := by
      have p2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpR : (0:ℝ)<p := by linarith
      have H : 0<d p := by
        unfold d
        rw [sub_pos,div_lt_iff₀ hpR]
        linarith
      exact (one_le_inv₀ H).mpr (by unfold d; linarith [show 0≤1/(p:ℝ) by positivity])
    rw [← Finset.prod_sdiff hSub]
    conv_lhs => rw [← one_mul (∏ p ∈ S.filter (fun p => p ∣ h), (d p)⁻¹)]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun p hp => (Hfac p (hSub hp)).trans' zero_le_one))
    have H := Finset.prod_le_prod (s:=h.primeFactors \ S.filter (fun p => p ∣ h))
      (f:=fun _ => (1:ℝ)) (g:=fun p => (d p)⁻¹)
      (fun _ _ => zero_le_one) (fun p hp => Hfac p (Finset.mem_sdiff.mp hp).1)
    simpa using H
  have hEuler : (∏ p ∈ h.primeFactors,(d p)⁻¹) = (h:ℝ)/(h.totient:ℝ) := by
    have H : (h.totient:ℝ) = (h:ℝ) * ∏ p ∈ h.primeFactors,((1:ℝ)-(p:ℝ)⁻¹) := by
      have HC := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors h)
      simpa only [map_mul,map_prod,map_sub,map_one,map_inv₀,map_natCast] using HC
    have hφ : (0:ℝ)<h.totient := by exact_mod_cast Nat.totient_pos.mpr hh
    have hR : (0:ℝ)<h := by exact_mod_cast hh
    have hD : (∏ p ∈ h.primeFactors,d p)=(h.totient:ℝ)/(h:ℝ) := by
      apply (eq_div_iff hR.ne').mpr
      simpa only [d,one_div,mul_comm] using H.symm
    rw [Finset.prod_inv_distrib,hD,inv_div]
  refine hcrit.trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_pow]
  exact mul_le_mul_of_nonneg_left (hc.trans_eq hEuler) (sq_nonneg _)

#print axioms pratt_two_step_euler_density
end
end Pratt
