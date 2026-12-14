import Suite.PrattV40QuantitativeKernelBridge
import Suite.PrattV40QuantitativeActualProfileScales
import Suite.PrattV40QuantitativeBadPrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open scoped BigOperators
open Filter
noncomputable section

/-- Number of actual low states; no prime-counting theorem is needed. -/
theorem actual_low_state_count_explicit (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime)
    (D : ℕ) (hD : ∀ p ∈ L, p ≤ D) [Fintype (Pratt.PrattFKLState L)] :
    Fintype.card (Pratt.PrattFKLState L) ≤ D ^ L.card := by
  let f (b : Pratt.PrattFKLState L) (p : L) : Fin D :=
    ⟨normalizedFKLState b p, (normalizedFKLState_bounds hL b p).2.trans_le (hD _ p.property)⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply (normalizedFKLStateEquiv L hL).injective
    apply Subtype.ext
    funext p
    exact congrArg (fun g : L → Fin D => (g p).val) hab
  simpa using Fintype.card_le_of_injective f hi

theorem actual_low_state_count_source :
    ∀ᶠ n : ℝ in atTop, ∀ (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime)
      (_ : Fintype (Pratt.PrattFKLState L)),
      (∀ p ∈ L, (p : ℝ) ≤ Real.sqrt n) →
      (Fintype.card (Pratt.PrattFKLState L):ℝ) ≤ Real.exp (n/100) := by
  have hh := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    (show 0 < (1/100 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), hh] with n hn hlog
  intro L hL inst hp
  letI := inst
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn
  have hD : ∀ p ∈ L, p ≤ ⌊Real.sqrt n⌋₊ := fun p h => Nat.le_floor (hp p h)
  have hc := actual_low_state_count_explicit L hL _ hD
  have h1 : (Fintype.card (Pratt.PrattFKLState L):ℝ) ≤ (Real.sqrt n)^L.card := by
    calc
      _ ≤ (↑⌊Real.sqrt n⌋₊:ℝ)^L.card := by exact_mod_cast hc
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.sqrt_nonneg _)) _
  have h2 : (L.card:ℝ) ≤ Real.sqrt n :=
    prime_card_le_cutoff L _ (Real.sqrt_nonneg _) (fun p h => ⟨hL p h,hp p h⟩)
  have hlog' : Real.log n ≤ (1/100)*Real.sqrt n := by
    simpa [Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg hn),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)] using hlog
  have hs' : 0 < Real.sqrt n := zero_lt_one.trans_le hs
  have hlogS : Real.log (Real.sqrt n) ≤ Real.log n := by
    rw [Real.log_sqrt hn0]
    linarith [Real.log_nonneg hn]
  apply h1.trans
  rw [← Real.exp_log hs', ← Real.exp_nat_mul]
  apply (Real.exp_le_exp).2
  calc
    _ ≤ Real.sqrt n * Real.log n := mul_le_mul h2 hlogS (Real.log_nonneg hs) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt n * ((1/100)*Real.sqrt n) := mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg _)
    _ = _ := by nlinarith [Real.sq_sqrt hn0]

/-- With the literal rates η=10⁻⁴, σ=0.01 and τ=0.05, the bad
prefix charge is less than half the fixed-pivot continuation gap. -/
theorem actual_source_bad_budget (n : ℝ) (hn : 1000 ≤ n) :
    2*Real.exp ((4*(1/10000)+1/100-1/20)*n) ≤ 1/131072 := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : (4*(1/10000)+1/100-1/20)*n ≤ -(18:ℕ)*Real.log 2 := by linarith
  have hp := Real.exp_le_exp.mpr he
  rw [show -(18:ℕ)*Real.log 2 = -(18 * Real.log 2) by ring,
    Real.exp_neg, show (18:ℝ) = ((18:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)] at hp
  linarith [show ((2:ℝ)^18)⁻¹ = 1/262144 by norm_num]

#print axioms actual_low_state_count_explicit
#print axioms actual_low_state_count_source
#print axioms actual_source_bad_budget
end
end QuantitativePratt
