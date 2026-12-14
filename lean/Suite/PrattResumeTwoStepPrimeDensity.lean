import Suite.PrattResumeTwoStepDensity
import Suite.PrattV14EulerPrimeProduct

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Omitting 2, 3 and the possible single initial prime divisor costs at
    most a factor 8 in the one-root sieve density. The same statement
    permits the local test with no divisors of n below the cutoff. -/
theorem pratt_cutoff_omit_initial_density (N n : ℕ) (hN : 0<N)
    (hn : ∀ p∈cutoffPrimes N,p∣n→p=n) :
    (∏ p∈(cutoffPrimes N).filter (fun p=>4≤p ∧ ¬p∣n),(1-1/(p:ℝ))) ≤
      8/Real.log ((N+1:ℕ):ℝ) := by
  classical
  let P := cutoffPrimes N
  let G := P.filter (fun p=>4≤p ∧ ¬p∣n)
  let A := P \ G
  let f (p : ℕ) : ℝ := 1-1/(p:ℝ)
  have hA (p : ℕ) (hp : p∈A) : p∈({2,3,n}:Finset ℕ) := by
    obtain ⟨hpP,hpG⟩ := Finset.mem_sdiff.mp hp
    have hp2 := (Finset.mem_filter.mp hpP).2.two_le
    by_cases H : 4≤p
    · have Hdiv : p∣n := by
        by_contra HH
        exact hpG (Finset.mem_filter.mpr ⟨hpP,H,HH⟩)
      have He := hn p hpP Hdiv
      simp [He]
    · have H' : p=2 ∨ p=3 := by omega
      rcases H' with rfl|rfl <;> simp
  have hCard : A.card≤3 := by
    have H := Finset.card_le_card hA
    refine H.trans ?_
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans_eq (by simp)) 1)
  have hF (p : ℕ) (hp : p∈P) : (1/2:ℝ)≤f p := by
    have hP : (2:ℝ)≤p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have H := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<2) hP
    unfold f
    linarith
  have hBad : (1/8:ℝ)≤∏ p ∈ A,f p := by
    calc
      _ = ((1/2:ℝ)^3) := by norm_num
      _ ≤ ((1/2:ℝ)^A.card) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hCard
      _ = ∏ p∈A,(1/2:ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod (fun _ _=>by norm_num)
        (fun p hp=>hF p (Finset.mem_sdiff.mp hp).1)
  have hProd : (1/8:ℝ)*(∏ p∈G,f p)≤ (Real.log ((N+1:ℕ):ℝ))⁻¹ := by
    calc
      _ ≤ (∏ p∈A,f p)*(∏ p∈G,f p) :=
        mul_le_mul_of_nonneg_right hBad (Finset.prod_nonneg (fun p hp=>
          (by norm_num : (0:ℝ)≤1/2).trans (hF p (Finset.mem_filter.mp hp).1)))
      _ = ∏ p∈P,f p := Finset.prod_sdiff (Finset.filter_subset _ _)
      _ ≤ _ := by simpa only [f,one_div] using pratt_complete_prime_density_upper N hN
  change (∏ p∈G,f p)≤_
  linarith [show (8:ℝ)/Real.log ((N+1:ℕ):ℝ)=8*(Real.log ((N+1:ℕ):ℝ))⁻¹ by ring]

#print axioms pratt_cutoff_omit_initial_density
end
end Pratt
