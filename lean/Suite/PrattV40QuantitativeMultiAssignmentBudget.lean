import Suite.PrattV40QuantitativeLowStateCount
import Suite.PrattV40QuantitativePrimeProduct

namespace QuantitativePratt
open Filter
open scoped BigOperators
noncomputable section

theorem actual_low_state_count_arbitrary_rate (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ n : ℝ in atTop, ∀ (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime)
      (_ : Fintype (Pratt.PrattFKLState L)),
      (∀ p ∈ L, (p : ℝ) ≤ Real.sqrt n) →
      (Fintype.card (Pratt.PrattFKLState L):ℝ) ≤ Real.exp (σ*n) := by
  have hh := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    hσ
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
  have hlog' : Real.log n ≤ σ*Real.sqrt n := by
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
    _ ≤ Real.sqrt n * (σ*Real.sqrt n) := mul_le_mul_of_nonneg_left hlog' (Real.sqrt_nonneg _)
    _ = _ := by nlinarith [Real.sq_sqrt hn0]


/-- Earlier group scales cost only a geometric fraction of the current
scale, with explicit small constant. -/
theorem earlier_multi_scales_budget (n i : ℕ) :
    999 * (∑ a ∈ Finset.range i, 1000^a*n) + n = 1000^i*n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,pow_succ,
      show (1000:ℕ)^i*1000*n = 1000*((1000:ℕ)^i*n) by ring]
    omega

/-- Count assignments simultaneously on all earlier target intervals.
This elementary bound is PNT-free. -/
theorem actual_earlier_multi_assignment_count (n i : ℕ) (hn : 0 < n)
    (T : ℕ → Finset ℕ)
    (hT : ∀ a < i, ∀ p ∈ T a, p.Prime ∧ 1000^a*n < p ∧ p ≤ 2*(1000^a*n)) :
    ((∏ a ∈ Finset.range i, (∏ p ∈ T a,p:ℕ) : ℕ) : ℝ) ≤
      Real.exp (((1000^i*n:ℕ):ℝ)/200) := by
  have hp : (∏ a ∈ Finset.range i, (∏ p ∈ T a,p:ℕ)) ≤
      ∏ a ∈ Finset.range i, (2:ℕ)^(4*(1000^a*n)) := by
    apply Finset.prod_le_prod' 
    intro a ha
    exact source_prime_product_le_two_pow (Nat.mul_pos (by positivity) hn) _ (hT a (Finset.mem_range.mp ha))
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] at hp
  have hq : ((∏ a ∈ Finset.range i, (∏ p ∈ T a,p:ℕ) : ℕ) : ℝ) ≤
      (2:ℝ)^(4*(∑ a ∈ Finset.range i, 1000^a*n)) := by exact_mod_cast hp
  apply hq.trans
  rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul]
  apply (Real.exp_le_exp).2
  have hg := earlier_multi_scales_budget n i
  have hcast : (999:ℝ)*((∑ a ∈ Finset.range i, 1000^a*n:ℕ):ℝ) + n =
      ((1000^i*n:ℕ):ℝ) := by exact_mod_cast hg
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ (↑(4*(∑ a ∈ Finset.range i, 1000^a*n:ℕ)):ℝ)*1 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ _ := by
      push_cast at hcast ⊢
      have hS : (0:ℝ) ≤ ∑ a ∈ Finset.range i, (1000:ℝ)^a*n := by positivity
      linarith [show (0:ℝ) ≤ n by positivity]

/-- Literal low-state and earlier-assignment price, now below the
source's exp(n_i/100) union budget. -/
theorem actual_multi_assignment_union_budget (n i : ℕ) (hn : 0 < n)
    (T : ℕ → Finset ℕ)
    (hT : ∀ a < i, ∀ p ∈ T a, p.Prime ∧ 1000^a*n < p ∧ p ≤ 2*(1000^a*n))
    (A : ℝ) (hA : 0 ≤ A) (hA' : A ≤ Real.exp ((n:ℝ)/200)) :
    A*((∏ a ∈ Finset.range i, (∏ p ∈ T a,p:ℕ) : ℕ) : ℝ) ≤
      Real.exp (((1000^i*n:ℕ):ℝ)/100) := by
  have hn' : (n:ℝ) ≤ ((1000^i*n:ℕ):ℝ) := by
    have hpow : 1 ≤ (1000:ℕ)^i := (show 0 < (1000:ℕ)^i by positivity)
    have hh := Nat.mul_le_mul_right n hpow
    rw [one_mul] at hh
    exact_mod_cast hh
  calc
    _ ≤ Real.exp ((n:ℝ)/200)*Real.exp (((1000^i*n:ℕ):ℝ)/200) :=
      mul_le_mul hA' (actual_earlier_multi_assignment_count n i hn T hT) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

theorem actual_three_bad_events_union_charge (n : ℝ) (hn : 300 ≤ n) :
    Real.exp (n/100) * (3*Real.exp (-n/20)) ≤ Real.exp (-n/30) := by
  have hlog : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [← Real.exp_log (by norm_num : (0:ℝ)<3), ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

#print axioms actual_low_state_count_arbitrary_rate
#print axioms earlier_multi_scales_budget
#print axioms actual_earlier_multi_assignment_count
#print axioms actual_multi_assignment_union_budget
#print axioms actual_three_bad_events_union_charge
end
end QuantitativePratt
