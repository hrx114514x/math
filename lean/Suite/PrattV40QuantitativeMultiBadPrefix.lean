import Suite.PrattV40QuantitativeMultiPrefixBudget
import Suite.PrattV40QuantitativeActualBadPrefix

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 700000 in
/-- One genuinely qualifying target interval in §5. The union over
earlier residues has already been absorbed in the bound on B; no
condition on any earlier residue is imposed on the actual history. -/
theorem actual_multi_prefix_bad_cost (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ s : ℕ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) k b
      (base : ℝ) (T : Finset ℕ) (hT : T ⊆ P)
      (W : Finset (SmoothHistory P hP k b)) (B : Finset (ℕ → ℕ)),
      0 < base → base ≤ s →
      (∀ p ∈ T, s < p ∧ p ≤ 2*s) →
      (∀ t ∈ W, SourceMultiPrefixBudget hP k b base s eta t) →
      (B.card:ℝ) ≤ ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-(s:ℝ)/30) →
      (∑ t ∈ W.filter (fun t => actualTargetVector T hT
        (smoothHistoryEndpoint hP k b t) ∈ B), smoothHistoryWeight hP k b t) ≤
        ENNReal.ofReal (2*Real.exp ((4*eta-1/30)*s)) := by
  have hr := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ), hr.eventually (actual_light_prefix_profiles eta heta)]
    with s hs hProf
  intro P hP h2 k b base T hT W B hbase hsc htarget hW hB
  let R := Real.exp (2*eta*s)
  obtain ⟨hR,hRad⟩ := hProf P hP h2 k b W
    (fun t ht => source_multi_prefix_implies_light hP k b base s eta t hbase hsc (hW t ht))
  have hprod (t) (ht : t ∈ W) :
      (∏ p ∈ T,p) ≤ Pratt.wordMultiplier (smoothHistoryWord hP k b t) := by
    have h1 := multi_prime_product_le_exp_three (by omega : 0<s) T
      (fun p hp => ⟨hP p (hT hp),htarget p hp⟩)
    have hpos (m : ℕ) (hm : m ∈ smoothHistoryWord hP k b t) : 0 < m :=
      (by decide : 0<2).trans_le (smoothHistoryWord_all_ge_two hP h2 k b t m hm)
    have hlog := (hW t ht).1.trans_eq (log_wordMultiplier_eq_sum hpos).symm
    have h2' := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by exact_mod_cast positive_wordMultiplier hpos)] at h2'
    exact_mod_cast h1.trans h2'
  have H := actual_bad_prefix_probability hP h2 T hT k b W ({()} : Finset Unit)
    (fun _ => B) (fun _ => ()) (fun t => actualTargetVector T hT (smoothHistoryEndpoint hP k b t))
    R R 1 B.card (Real.exp_nonneg _) (by simp) (fun _ _ => le_rfl) hR hprod hRad (by
      intro t ht p hp
      simp [actualTargetVector,hp,Nat.ModEq.refl])
  have H' : (∑ t ∈ W.filter (fun t => actualTargetVector T hT
      (smoothHistoryEndpoint hP k b t) ∈ B), smoothHistoryWeight hP k b t) ≤
      (B.card:ℝ≥0∞)*ENNReal.ofReal (2*R*R/(∏ p ∈ T,p:ℕ)) := by simpa using H
  refine H'.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hPpos : (0:ℝ) < (∏ p ∈ T,p:ℕ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => (hP p (hT hp)).pos)
  have H2 := prefix_badcost_exponent (∏ p ∈ T,p:ℕ) R R B.card 1 s eta 0 (1/30)
    hPpos (Real.exp_nonneg _) (Real.exp_nonneg _) (by positivity) (by positivity)
    le_rfl le_rfl (by convert hB using 2 <;> ring) (by simp)
  simpa only [one_mul,add_zero] using H2

#print axioms actual_multi_prefix_bad_cost
end
end QuantitativePratt
