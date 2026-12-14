import Suite.PrattResumeLabelHigherPowerHarmonic
import Suite.PrattResumeLabelThetaFactorial

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def prattLabelPrimeLogPrefix (N : ℕ) : ℝ :=
  ∑ p∈(Finset.Icc 1 N).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)

/-- Elementary sharp leading coefficient: no prime number theorem. -/
theorem pratt_label_prime_log_prefix_mertens (N : ℕ) (hN : 0<N) :
    Real.log (N:ℝ)-(1+prattLabelHigherPowerConstant)≤prattLabelPrimeLogPrefix N ∧
    prattLabelPrimeLogPrefix N≤Real.log (N:ℝ)+4*Real.log 2 := by
  classical
  let I := Finset.Icc 1 N
  let P := I.filter Nat.Prime
  let S := I.filter (fun n=>¬n.Prime)
  let F (n : ℕ) := ((N/n:ℕ):ℝ)*prattLabelVonMangoldt n
  let R := prattLabelPrimeLogPrefix N
  let C := prattLabelHigherPowerConstant
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  have hF (n : ℕ) : 0≤F n := mul_nonneg (by positivity)
    (by rw [pratt_label_von_mangoldt_exact]; exact ArithmeticFunction.vonMangoldt_nonneg)
  have hFP (p : ℕ) (hp : p∈P) : prattLabelVonMangoldt p=Real.log (p:ℝ) := by
    rw [pratt_label_von_mangoldt_exact,ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hS : (∑ n∈I,F n)=(∑ p∈P,F p)+(∑ n∈S,F n) :=
    (Finset.sum_filter_add_sum_filter_not I Nat.Prime F).symm
  have hSF : (∑ n∈I,F n)=Real.log (N.factorial:ℝ) := pratt_label_von_mangoldt_factorial N
  have hR : (N:ℝ)*R=∑ p∈P,(N:ℝ)/(p:ℝ)*Real.log (p:ℝ) := by
    unfold R prattLabelPrimeLogPrefix
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p hp=>by ring)
  have hPS : (∑ p∈P,F p)≤(N:ℝ)*R := by
    rw [hR]
    apply Finset.sum_le_sum
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    unfold F
    rw [hFP p hp]
    exact mul_le_mul_of_nonneg_right Nat.cast_div_le
      (Real.log_nonneg (by exact_mod_cast hpP.one_lt.le))
  have hRest : (∑ n∈S,F n)≤(N:ℝ)*C := by
    calc
      _ ≤ ∑ n∈S,(N:ℝ)*(prattLabelVonMangoldt n/(n:ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        unfold F
        rw [show (N:ℝ)*(prattLabelVonMangoldt n/(n:ℝ))=((N:ℝ)/n)*prattLabelVonMangoldt n by ring]
        exact mul_le_mul_of_nonneg_right Nat.cast_div_le
          (by rw [pratt_label_von_mangoldt_exact]; exact ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (pratt_label_higher_power_harmonic N) hNr.le
  have hPgap (p : ℕ) (hp : p∈P) : (N:ℝ)/(p:ℝ)≤((N/p:ℕ):ℝ)+1 := by
    have hpP := (Finset.mem_filter.mp hp).2
    have hpr : (0:ℝ)<p := by exact_mod_cast hpP.pos
    have H := Nat.div_add_mod N p
    have HE : (p:ℝ)*((N/p:ℕ):ℝ)+(N%p:ℕ)=N := by exact_mod_cast H
    have HL : ((N%p:ℕ):ℝ)≤p := by exact_mod_cast (Nat.mod_lt N hpP.pos).le
    apply (div_le_iff₀ hpr).mpr
    nlinarith only [HE,HL]
  have hPX : (N:ℝ)*R≤(∑ p∈P,F p)+(∑ p∈P,Real.log (p:ℝ)) := by
    rw [hR,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2
    unfold F
    rw [hFP p hp]
    have hL : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
    convert mul_le_mul_of_nonneg_right (hPgap p hp) hL using 1 <;> ring
  have hTheta := pratt_label_theta_linear_bound P N hN (fun p hp=>
    ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hFact := pratt_label_log_factorial_elementary N
  have hPbound : (∑ p∈P,F p)≤Real.log (N.factorial:ℝ) := hSF ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _=>hF n)
  have hRlow : (N:ℝ)*(Real.log (N:ℝ)-(1+C))≤(N:ℝ)*R := by
    nlinarith only [hFact.1,hSF,hS,hPS,hRest]
  have hRhi : (N:ℝ)*R≤(N:ℝ)*(Real.log (N:ℝ)+4*Real.log 2) := by
    nlinarith only [hFact.2,hPX,hPbound,hTheta]
  exact ⟨le_of_mul_le_mul_left hRlow hNr,le_of_mul_le_mul_left hRhi hNr⟩

#print axioms pratt_label_prime_log_prefix_mertens
end
end Pratt
