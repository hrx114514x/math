import Suite.PrattV14FinitePrattAP

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- Explicit finite Pratt AP exceptional-count theorem for the actual
    geometric upper sieve. All arithmetic/sieve/Fourier/Markov estimates
    are proved; the displayed parameters are not yet asymptotically
    optimized to the manuscript's O(Q e^{-H}) form. -/
theorem finite_Pratt_AP_actual_sieve
    (Q M Z C L k : ℕ) (z U T : ℝ) (hL : 2≤L) (hLZ : (L:ℝ)≤z)
    (hScale : Real.exp (4*((C:ℝ)+1)*Real.log z)≤(Z:ℝ))
    (hQ : Z≤Q) (hU : 1<U) (hUM : U≤M) (hT : 0<T) :
    ∃ P : ℕ, (2:ℝ)^P≤Real.log z/Real.log (L:ℝ) ∧
      let C₀ := 1+Real.log (Z:ℝ)
      let d₀ := (Real.log ((⌊z⌋₊+1:ℕ):ℝ))⁻¹ * Real.exp ((4/3:ℝ)*Real.exp 24/(4:ℝ)^C)
      let K := 2*(C+P)*(P+1)
      let H := ⌈Real.exp (8*((C+P:ℕ)+1)*Real.log L)⌉₊
      (((Finset.range Q).filter (fun j => (Q+1+j).Prime ∧
        ((Finset.Ioc M (2*M)).card:ℝ)*d₀+C₀*(⌈U^2⌉₊:ℝ)^2+T <
          (dyadicPrimeSuccessorCount M (Q+1+j):ℝ))).card:ℝ) ≤
      ((Q:ℝ)*((C₀^(2*k)*((3*(M:ℝ))^(2*k)/(Real.sqrt U)^k)) *
        (((H+1:ℕ):ℝ)^(2*k)*(((2*k)*K:ℕ):ℝ)^((2*k)*K)*
          (2+∑ p∈cutoffPrimes Z,1/(p:ℝ))^((2*k)*K))) +
      (Z:ℝ)^(4*k)*(C₀*((Finset.Ioc M (2*M)).card:ℝ))^(2*k)) / T^(2*k) := by
  classical
  have hz : 2≤z := (show (2:ℝ)≤L by exact_mod_cast hL).trans hLZ
  obtain ⟨J,hJ⟩ := sourceGeometricSieve_support_and_constant z hz C
  dsimp only at hJ
  let B := actualGeometricBand (sourceSieveEndpoint z) J ⌊z⌋₊
  let K₀ (i : Fin J) := C+i.val
  let hP := actualGeometricBand_prime (sourceSieveEndpoint z) J ⌊z⌋₊
  let hB := actualGeometricBand_disjoint (sourceSieveEndpoint z) J ⌊z⌋₊
    (sourceSieveEndpoint_antitone z (by linarith))
  let c := sieveConductorCoefficient (B:=B) (K:=K₀)
  let d₀ := (Real.log ((⌊z⌋₊+1:ℕ):ℝ))⁻¹ * Real.exp ((4/3:ℝ)*Real.exp 24/(4:ℝ)^C)
  let C₀ := 1+Real.log (Z:ℝ)
  have hDen (u : UpperSieveChoices B K₀) : upperSieveDenominator u≤Z := by
    have H := Real.exp_le_exp.mpr (hJ.1 u)
    rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (upperSieveDenominator_squarefree hP u).ne_zero)] at H
    exact_mod_cast H.trans hScale
  have hzZ : z≤(Z:ℝ) := by
    have H : Real.log z≤4*((C:ℝ)+1)*Real.log z := by nlinarith [Real.log_nonneg (show 1≤z by linarith),show (0:ℝ)≤C by positivity]
    exact (Real.exp_log (show 0<z by linarith) ▸ Real.exp_le_exp.mpr H).trans hScale
  have hZ0 : 1≤Z := by exact_mod_cast (show (1:ℝ)≤Z by linarith)
  have hC₀ : 0≤C₀ := by dsimp [C₀]; linarith [Real.log_nonneg (show (1:ℝ)≤Z by exact_mod_cast hZ0)]
  have hSmall (i : Fin J) (p : ℕ) (hp : p∈B i) : p≤Z := by
    have hpz : p≤⌊z⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    have Hp : (p:ℝ)≤z := ((show (p:ℝ)≤⌊z⌋₊ by exact_mod_cast hpz)).trans (Nat.floor_le (by linarith))
    exact_mod_cast Hp.trans hzZ
  obtain ⟨P,hPSize,hModes⟩ := actualHighConductors_source_inputs z J C L Z hL hLZ hDen U
  let K := 2*(C+P)*(P+1)
  let H := ⌈Real.exp (8*((C+P:ℕ)+1)*Real.log L)⌉₊
  let R := actualHighConductors B K₀ Z U
  let S := Finset.Ioc M (2*M)
  let HR (r : ℕ) (hr : r∈R) : Squarefree r ∧ r≤Z := ⟨(hModes r hr).1,(hModes r hr).2.1⟩
  have Hcoeff (r : ℕ) (hr : 0<r) (hR : r≤Z) : ‖c r‖≤C₀/(r:ℝ) :=
    sieveConductorCoefficient_harmonic_uniform hP hB Z r hr hDen hR
  have HM (m : ℕ) (hm : m∈S) : m≤2*M := (Finset.mem_Ioc.mp hm).2
  have Hcard : S.card≤2*M := by
    have HE : S.card=M := by simp [S,Nat.card_Ioc]; omega
    omega
  have hMarkov := actualHighFrequency_bad_count R Z k (Q+1) Q HR S M L K H HM Hcard
    U C₀ T hU.le hUM hC₀ hT c (fun r hr=>
      ⟨(hModes r hr).2.2.1,(hModes r hr).2.2.2.1,(hModes r hr).2.2.2.2.1,(hModes r hr).2.2.2.2.2⟩)
  have hIn := dyadic_prime_bad_subset_high_modes B K₀ M (Q+1) Q Z hZ0 hP hB hSmall
    (Nat.lt_succ_of_le hQ) hDen U C₀ d₀ T hU hC₀ hJ.2 Hcoeff
  let Bad := (Finset.range Q).filter (fun j => (Q+1+j).Prime ∧
    ((Finset.Ioc M (2*M)).card:ℝ)*d₀+C₀*(⌈U^2⌉₊:ℝ)^2+T <
      (dyadicPrimeSuccessorCount M (Q+1+j):ℝ))
  let BadHigh := (Finset.range Q).filter (fun j =>
    T<‖actualHighFrequencySum R (fun r hr=>(HR r hr).1) S c (Q+1+j)‖)
  have hIn' : (Bad.card:ℝ)≤(BadHigh.card:ℝ) := Nat.cast_le.mpr hIn
  exact ⟨P,hPSize,hIn'.trans hMarkov⟩

#print axioms finite_Pratt_AP_actual_sieve
end
end Pratt
