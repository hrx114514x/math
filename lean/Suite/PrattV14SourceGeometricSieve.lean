import Suite.PrattV14GeometricBandPartition
import Suite.PrattV14GeometricSieveBudget

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

def sourceSieveEndpoint (z : ℝ) (i : ℕ) : ℝ := Real.exp (Real.log z/(2:ℝ)^i)

theorem sourceSieveEndpoint_zero (z : ℝ) (hz : 0<z) : sourceSieveEndpoint z 0=z := by
  simp [sourceSieveEndpoint,Real.exp_log hz]

theorem sourceSieveEndpoint_square (z : ℝ) (i : ℕ) :
    sourceSieveEndpoint z i = (sourceSieveEndpoint z (i+1))^2 := by
  rw [sourceSieveEndpoint,sourceSieveEndpoint,pow_two,← Real.exp_add]
  congr 1
  rw [pow_succ]
  have H : (2:ℝ)^i≠0 := by positivity
  field_simp [H] <;> ring

theorem sourceSieveEndpoint_antitone (z : ℝ) (hz : 1≤z) : Antitone (sourceSieveEndpoint z) := by
  intro i j hij
  unfold sourceSieveEndpoint
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (Real.log_nonneg hz) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)

theorem sourceSieveEndpoint_eventually_small (z : ℝ) : ∃ J,sourceSieveEndpoint z J<2 := by
  have hlog := Real.log_pos (show (1:ℝ)<2 by norm_num)
  obtain ⟨J,hJ⟩ := exists_nat_gt (Real.log z/Real.log 2)
  refine ⟨J,?_⟩
  have Hpow : ∀ n : ℕ,(n:ℝ)≤(2:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      have H1 : (1:ℝ)≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
      linarith
  rw [← Real.exp_log (show (0:ℝ)<2 by norm_num),sourceSieveEndpoint]
  apply Real.exp_lt_exp.mpr
  have hh := (div_lt_iff₀ hlog).mp (hJ.trans_le (Hpow J))
  apply (div_lt_iff₀ (show (0:ℝ)<(2:ℝ)^J by positivity)).mpr
  linarith

/-- Concrete manuscript bands z^(2^(-i-1)) < p ≤ z^(2^(-i)), fully
    instantiated with a finite crossing below 2: denominator support
    and the analytic bound on the exact zero-frequency coefficient. -/
theorem sourceGeometricSieve_support_and_constant (z : ℝ) (hz : 2≤z) (C : ℕ) :
    ∃ J : ℕ,
      let B := actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊
      (∀ u : UpperSieveChoices B (fun i=>C+i.val),
        Real.log (upperSieveDenominator u:ℕ)≤4*((C:ℝ)+1)*Real.log z) ∧
      ‖sieveConductorCoefficient (B:=B) (K:=fun i=>C+i.val) 1‖ ≤
        (Real.log ((⌊z⌋₊+1:ℕ):ℝ))⁻¹ * Real.exp ((4/3:ℝ)*Real.exp 24/(4:ℝ)^C) := by
  obtain ⟨J,hJ⟩ := sourceSieveEndpoint_eventually_small z
  refine ⟨J,?_⟩
  dsimp
  have hz0 : 0<z := by linarith
  have hz1 : 1≤z := by linarith
  have HN : 0<⌊z⌋₊ := Nat.lt_of_lt_of_le (by decide : 0<2) ((Nat.le_floor_iff hz0.le).mpr (by exact_mod_cast hz))
  have hTop : ((⌊z⌋₊:ℕ):ℝ)≤sourceSieveEndpoint z 0 := by
    rw [sourceSieveEndpoint_zero z hz0]
    exact Nat.floor_le hz0.le
  refine ⟨?_, actualGeometricBand_constant_upper (sourceSieveEndpoint z) J C ⌊z⌋₊ HN
    hTop hJ (sourceSieveEndpoint_antitone z hz1) (fun i=>(Real.exp_pos _).le)
    (fun i _=>sourceSieveEndpoint_square z i)⟩
  intro u
  apply upperSieve_geometric_support J C z hz1 _
    (actualGeometricBand_prime _ _ _) (actualGeometricBand_disjoint _ _ _ (sourceSieveEndpoint_antitone z hz1)) _ u
  intro i p hp
  have hh := (Finset.mem_filter.mp hp).2.2
  have hP := actualGeometricBand_prime _ _ _ i p hp
  exact (Real.log_le_log (by exact_mod_cast hP.pos) hh).trans_eq (Real.log_exp _)

#print axioms sourceSieveEndpoint_eventually_small
#print axioms sourceGeometricSieve_support_and_constant
end
end Pratt
