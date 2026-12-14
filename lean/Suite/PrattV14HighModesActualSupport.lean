import Suite.PrattV14SourceCrossingSize
import Suite.PrattV14SieveCoefficientBound
import Suite.PrattV14SortedPaddedPrimes

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {I : Type*} [Fintype I] [DecidableEq I]

def actualHighConductors (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ) (U : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Z+1)).filter (fun r=>U^2≤(r:ℝ) ∧
    ∃ u : UpperSieveChoices B K,r∣upperSieveDenominator u)

theorem sieveConductorCoefficient_zero_of_no_divisor {B : I→Finset ℕ} {K : I→ℕ}
    (r : ℕ) (h : ∀ u : UpperSieveChoices B K,¬r∣upperSieveDenominator u) :
    sieveConductorCoefficient (B:=B) (K:=K) r=0 := by
  simp [sieveConductorCoefficient,h]

theorem sieveConductorCoefficient_harmonic_uniform {B : I→Finset ℕ} {K : I→ℕ}
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (Z r : ℕ) (hr : 0<r) (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (hR : r≤Z) :
    ‖sieveConductorCoefficient (B:=B) (K:=K) r‖≤(1+Real.log (Z:ℝ))/(r:ℝ) := by
  have H := sieveConductorCoefficient_harmonic hP hB Z r hr hZ hR
  have hz : 0<Z/r := Nat.div_pos hR hr
  have hlog : Real.log ((Z/r:ℕ):ℝ)≤Real.log (Z:ℝ) :=
    Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast Nat.div_le_self Z r)
  exact H.trans (by
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (add_le_add_left hlog 1) (inv_nonneg.mpr (Nat.cast_nonneg r)))

/-- Instantiate all hypotheses on conductors in the actual high sieve:
    genuine geometric denominator, sharp small and large parts, exact
    squarefree support, and uniform c_r coefficient bound. -/
theorem actualHighConductors_source_inputs (z : ℝ) (J C L Z : ℕ) (hL : 2≤L)
    (hZ : (L:ℝ)≤z)
    (hDen : ∀ u : UpperSieveChoices (actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊)
      (fun i=>C+i.val),upperSieveDenominator u≤Z) (U : ℝ) :
    ∃ T : ℕ,
      (2:ℝ)^T≤Real.log z/Real.log (L:ℝ) ∧
      ∀ r∈actualHighConductors (actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊)
        (fun i=>C+i.val) Z U,
      Squarefree r ∧ r≤Z ∧ U^2≤(r:ℝ) ∧
        ‖sieveConductorCoefficient (B:=actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊)
          (K:=fun i=>C+i.val) r‖≤(1+Real.log (Z:ℝ))/(r:ℝ) ∧
        (conductorLargeFactors L r).card≤ 2*(C+T)*(T+1) ∧
        (∏ p∈conductorSmallFactors L r,p) ≤
          ⌈Real.exp (8*((C+T:ℕ)+1)*Real.log L)⌉₊ := by
  classical
  obtain ⟨T,hT,HP⟩ := sourceGeometricSieve_conductor_parts_indexed z L J C hL hZ
  refine ⟨T,hT,?_⟩
  intro r hr
  obtain ⟨hR,hU,u,hd⟩ := Finset.mem_filter.mp hr
  let hP := actualGeometricBand_prime (sourceSieveEndpoint z) J ⌊z⌋₊
  have hD := upperSieveDenominator_squarefree hP u
  have hSq := hD.squarefree_of_dvd hd
  have hR' : r≤Z := Nat.le_of_lt_succ (Finset.mem_range.mp hR)
  have hz1 : 1≤z := by
    have HH : (2:ℝ)≤L := by exact_mod_cast hL
    linarith
  have hCo := sieveConductorCoefficient_harmonic_uniform hP
    (actualGeometricBand_disjoint (sourceSieveEndpoint z) J ⌊z⌋₊ (sourceSieveEndpoint_antitone z hz1))
    Z r (Nat.pos_of_ne_zero hSq.ne_zero) hDen hR'
  obtain ⟨hLC,hSL⟩ := HP u r hd
  refine ⟨hSq,hR',hU,hCo,hLC,?_⟩
  have HPos : 0<∏ p∈conductorSmallFactors L r,p :=
    Finset.prod_pos (fun p hp=>(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
  have Hexp := Real.exp_le_exp.mpr hSL
  rw [Real.exp_log (by exact_mod_cast HPos)] at Hexp
  exact_mod_cast Hexp.trans (Nat.le_ceil _)

#print axioms actualHighConductors_source_inputs
end
end Pratt
