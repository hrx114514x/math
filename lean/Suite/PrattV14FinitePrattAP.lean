import Suite.PrattV14DyadicSieveSplit
import Suite.PrattV14HighModesMarkov

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type*} [Fintype I] [DecidableEq I]

def dyadicPrimeSuccessorCount (M q : ℕ) : ℤ :=
  ∑ m∈Finset.Ioc M (2*M),if (m*q+1).Prime then 1 else 0

/-- Literal prime-successor count split into the proven main constant,
    proven pointwise small-mode bound, and the actual high oscillation. -/
theorem dyadic_prime_count_with_high_oscillation
    (B : I→Finset ℕ) (K : I→ℕ) (M q Z : ℕ) (hZ0 : 1≤Z)
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hSmall : ∀ i p,p∈B i→p≤Z) (hq : q.Prime) (hQ : Z<q)
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (U C₀ d₀ : ℝ) (hU : 1<U) (hC₀ : 0≤C₀)
    (hD : ‖sieveConductorCoefficient (B:=B) (K:=K) 1‖≤d₀)
    (hC : ∀ r : ℕ, 0 < r → r ≤ Z → ‖sieveConductorCoefficient (B:=B) (K:=K) r‖≤C₀/(r:ℝ)) :
    (dyadicPrimeSuccessorCount M q:ℝ) ≤
      ((Finset.Ioc M (2*M)).card:ℝ)*d₀ + C₀*(⌈U^2⌉₊:ℝ)^2 +
        ‖actualHighFrequencySum (actualHighConductors B K Z U)
          (actualHighConductors_squarefree B K Z U hP) (Finset.Ioc M (2*M))
          (sieveConductorCoefficient (B:=B) (K:=K)) q‖ := by
  classical
  let S := Finset.Ioc M (2*M)
  let c := sieveConductorCoefficient (B:=B) (K:=K)
  let R₀ := actualSieveSmallConductors B K Z U
  let R₁ := actualHighConductors B K Z U
  have hR₀ := actualSieveSmallConductors_support B K Z U hP
  let H₀ := actualHighFrequencySum R₀ (fun r hr=>(hR₀ r hr).1) S c q
  let H₁ := actualHighFrequencySum R₁ (actualHighConductors_squarefree B K Z U hP) S c q
  have H := upperSieve_dyadic_prime_bound B K M q Z hZ0 hP hB hSmall hq hQ hZ
  rw [← sieveConductorCoefficient_one_factorization B K hP hB,
    actualSieve_nonconstant_split B K Z U hU,
    ← actualHighFrequency_eq_grouped R₀ (fun r hr=>(hR₀ r hr).1) S c q,
    ← actualHighFrequency_eq_grouped R₁ (actualHighConductors_squarefree B K Z U hP) S c q] at H
  have H' : (dyadicPrimeSuccessorCount M q:ℝ) ≤ (S.card*c 1+(H₀+H₁)).re := by
    unfold dyadicPrimeSuccessorCount
    push_cast
    simpa only [Int.cast_one] using H
  have hL : ‖H₀‖≤C₀*(⌈U^2⌉₊:ℝ)^2 :=
    actualSmallFrequency_bound R₀ ⌈U^2⌉₊ M q
      (fun r hr=>⟨(hR₀ r hr).1,(hR₀ r hr).2.1,(hR₀ r hr).2.2.2⟩)
      c C₀ hC₀ (fun r hr=>hC r (by have := (hR₀ r hr).2.1; omega) (hR₀ r hr).2.2.1)
  have hMain : (S.card*c 1:ℂ).re≤(S.card:ℝ)*d₀ := by
    calc
      _ ≤ ‖(S.card*c 1:ℂ)‖ := Complex.re_le_norm _
      _ = (S.card:ℝ)*‖c 1‖ := by rw [norm_mul,Complex.norm_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  rw [Complex.add_re,Complex.add_re] at H'
  exact H'.trans (by linarith [hMain,hL,Complex.re_le_norm H₀,Complex.re_le_norm H₁])

/-- The prime tests do not cost an assumed distribution: the bad-prime
    indices form an actual subset of the all-integer high-mode tail. -/
theorem dyadic_prime_bad_subset_high_modes
    (B : I→Finset ℕ) (K : I→ℕ) (M q N Z : ℕ) (hZ0 : 1≤Z)
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hSmall : ∀ i p,p∈B i→p≤Z) (hQ : Z<q)
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (U C₀ d₀ T : ℝ) (hU : 1<U) (hC₀ : 0≤C₀)
    (hD : ‖sieveConductorCoefficient (B:=B) (K:=K) 1‖≤d₀)
    (hC : ∀ r : ℕ, 0 < r → r ≤ Z → ‖sieveConductorCoefficient (B:=B) (K:=K) r‖≤C₀/(r:ℝ)) :
    ((Finset.range N).filter (fun j => (q+j).Prime ∧
      ((Finset.Ioc M (2*M)).card:ℝ)*d₀ + C₀*(⌈U^2⌉₊:ℝ)^2+T <
        (dyadicPrimeSuccessorCount M (q+j):ℝ))).card ≤
      ((Finset.range N).filter (fun j=>T<‖actualHighFrequencySum (actualHighConductors B K Z U)
        (actualHighConductors_squarefree B K Z U hP) (Finset.Ioc M (2*M))
        (sieveConductorCoefficient (B:=B) (K:=K)) (q+j)‖)).card := by
  classical
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjRange,hq,hjCount⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hjRange,?_⟩
  have H := dyadic_prime_count_with_high_oscillation B K M (q+j) Z hZ0 hP hB hSmall
    hq (hQ.trans_le (Nat.le_add_right _ _)) hZ U C₀ d₀ hU hC₀ hD hC
  linarith

#print axioms dyadic_prime_count_with_high_oscillation
#print axioms dyadic_prime_bad_subset_high_modes
end
end Pratt
