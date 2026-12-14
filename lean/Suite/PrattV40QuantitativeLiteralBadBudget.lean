import Suite.PrattV40QuantitativeLiteralProfile
import Suite.PrattV40QuantitativeActualBadPrefix
import Suite.PrattV40QuantitativeLowStateCount
import Suite.PrattV40QuantitativeActualFullBlock

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Filter Classical
noncomputable section

/-- Source's actual all-start bad-prefix budget with numerical constants.
Only the target squarefree product bound and the exceptional-vector
cardinality are arithmetic inputs, not prefix statistics. -/
theorem actual_literal_bad_prefix_budget :
    ∀ᶠ n : ℝ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) k b
      (T : Finset ℕ) (hT : T ⊆ P)
      (W : Finset (SmoothHistory P hP k b)) (E : Type*)
      (F : Finset E) (bad : E → Finset (ℕ → ℕ))
      (low : SmoothHistory P hP k b → E) (v : SmoothHistory P hP k b → (ℕ → ℕ)),
      (∀ x ∈ W, SourceLightBudget hP k b n (n^2) ((1/10000)*n) x) →
      (∏ p ∈ T, p) ≤ 2^k →
      (F.card : ℝ) ≤ Real.exp (n/100) →
      (∀ e ∈ F, ((bad e).card:ℝ) ≤ (∏ p ∈ T,p:ℕ) * Real.exp (-n/20)) →
      (∀ x ∈ W, ∀ p : P, p.val ∈ T →
        normalizedFKLState (smoothHistoryEndpoint hP k b x) p ≡ v x p.val [MOD p.val]) →
      (∑ x ∈ W.filter (fun x => low x ∈ F ∧ v x ∈ bad (low x)),
        smoothHistoryWeight hP k b x) ≤ ENNReal.ofReal (1/131072) := by
  filter_upwards [eventually_ge_atTop (1000:ℝ),
    actual_light_prefix_profiles (1/10000) (by norm_num)] with n hn hprof
  intro P hP h2 k b T hT W E F bad low v hLight hProd hF hbad hv
  obtain ⟨hB,hR⟩ := hprof P hP h2 k b W hLight
  let R := Real.exp ((2*(1/10000))*n)
  let K := F.sup (fun e => (bad e).card)
  have hpp : 0 < ∏ p ∈ T, p :=
    Finset.prod_pos (fun p hp => (hP p (hT hp)).pos)
  have hnK : (K:ℝ) ≤ (∏ p ∈ T,p:ℕ) * Real.exp (-n/20) := by
    let B := (∏ p ∈ T,p:ℕ) * Real.exp (-n/20)
    have hb0 : 0 ≤ B := by dsimp [B]; positivity
    have hk : K ≤ ⌊B⌋₊ := Finset.sup_le (fun e he => Nat.le_floor (hbad e he))
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le hb0)
  have hbb := actual_bad_prefix_probability hP h2 T hT k b W F bad low v R R F.card K
    (Real.exp_nonneg _) le_rfl
    (fun e he => Finset.le_sup (f := fun e => (bad e).card) he) hB
    (fun x _ => hProd.trans (actual_history_word_product_ge hP h2 k b x))
    hR hv
  refine hbb.trans ?_
  have hC : 0 ≤ 2*R*R/(∏ p ∈ T,p:ℕ) := by positivity
  have hr := prefix_badcost_exponent (∏ p ∈ T,p:ℕ) R R K F.card n
    (1/10000) (1/100) (1/20) (by exact_mod_cast hpp) (Real.exp_nonneg _)
    (Real.exp_nonneg _) (by positivity) (by positivity) le_rfl le_rfl
    (by convert hnK using 2 <;> ring) (by convert hF using 1 <;> ring)
  have hcon : (F.card:ℝ≥0∞) * K * ENNReal.ofReal (2 * R * R / (∏ p ∈ T,p:ℕ)) =
      ENNReal.ofReal ((F.card:ℝ)*K*(2*R*R/(∏ p ∈ T,p:ℕ))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hcon]
  exact ENNReal.ofReal_le_ofReal (hr.trans (actual_source_bad_budget n hn))

#print axioms actual_literal_bad_prefix_budget
end
end QuantitativePratt
