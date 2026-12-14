import Suite.PrattV40QuantitativeActualMultiCountableContinuation
import Suite.PrattV40QuantitativeActualMarkMomentLedger
import Suite.PrattV40QuantitativeSourceMultiCutoff

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1900000

/-- At one actual target prime and time, the original continuation
event can use only the virtual histories that avoid its pivot
residue. The exact hit mass is removed, without a pair estimate. -/
theorem actual_multi_two_test_exact_gap {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime)
    (h2 : 2∈L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s j : ℕ) (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (q : P) (hq : n≤(q.val:ℝ)) (k : ℕ) (hk : k≤m)
    (p : P) (hp : n≤(p.val:ℝ)) (hj : j≤m) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let Hit := G.filter (fun y=>
      Pratt.wordOffset ((smoothHistoryWord hL m c y).take j) ≡ normalizedFKLState b p [MOD p.val] ∨
      Pratt.wordOffset ((smoothHistoryWord hL m c y).take k) ≡ normalizedFKLState b q [MOD q.val])
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤
      (∑ y∈G,smoothHistoryWeight hL m c y)-(∑ y∈Hit,smoothHistoryWeight hL m c y) := by
  intro c G Hit
  let E (y : SmoothHistory L hL m c) :=
    Pratt.wordOffset ((smoothHistoryWord hL m c y).take j) ≡ normalizedFKLState b p [MOD p.val] ∨
    Pratt.wordOffset ((smoothHistoryWord hL m c y).take k) ≡ normalizedFKLState b q [MOD q.val]
  let S := G.filter (fun y=>¬E y)
  have hs (y) : y∈Hit ↔ y∈G ∧ E y := by simp only [Hit,Finset.mem_filter,E]
  have hnot : p.val∉L := by
    rw [hLdef]
    exact source_target_prime_outside_low n hn P p.val hp
  have hnotq : q.val∉L := by
    rw [hLdef]
    exact source_target_prime_outside_low n hn P q.val hq
  have mass :
      (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
        then smoothHistoryWeight hP m b t else 0)≤∑ y∈S,smoothHistoryWeight hL m c y := by
    apply actual_history_event_bound_of_finite_subevents
    intro X hX
    have hLow (x : SmoothHistory P hP m b) (hx : x∈X) :
        ∀ a∈smoothHistoryWord hP m b x,∀ q,q.Prime→q∣a→q∈L := by
      intro a ha q hq hd
      rw [hLdef]
      have h := source_multi_continuation_implies_light hP m b n eta s (by linarith) x (hX x hx)
      exact Finset.mem_filter.mpr ⟨smoothHistoryWord_prime_support hP m b x a ha q hq hd,
        literal_light_continuation_low hP (hLP h2) m b x n eta hn heta h.1 h.2 a ha q hq hd⟩
    apply actual_virtual_event_mass_bound hLP hP hL m b X S hLow
    intro x hx y hWord _
    apply Finset.mem_filter.mpr
    refine ⟨(mem_sourceMultiVirtualFinset hL h2 m c n eta s (by linarith) y).mpr ?_,?_⟩
    · unfold SourceMultiContinuationBudget
      rw [hWord]
      exact hX x hx
    · dsimp only [E]
      rw [hWord]
      exact fun hh => hh.elim
        (actual_history_offset_avoids_start hP m b x p hnot (hLow x hx) j
          (by rw [smoothHistoryWord_length]; exact hj))
        (actual_history_offset_avoids_start hP m b x q hnotq (hLow x hx) k
          (by rw [smoothHistoryWord_length]; exact hk))
  have parts : (∑ y∈Hit,smoothHistoryWeight hL m c y)+(∑ y∈S,smoothHistoryWeight hL m c y)
      = ∑ y∈G,smoothHistoryWeight hL m c y :=
    Finset.sum_filter_add_sum_filter_not G E (smoothHistoryWeight hL m c)
  have hHitFinite : (∑ y∈Hit,smoothHistoryWeight hL m c y)≠⊤ := by
    have H := ENNReal.sum_le_tsum Hit (f:=smoothHistoryWeight hL m c)
    rw [smoothHistoryLaw_total] at H
    exact ne_of_lt (lt_of_le_of_lt H (by simp))
  apply mass.trans
  rw [←parts,add_comm,ENNReal.add_sub_cancel_right hHitFinite]

/-- Two genuine clocks and pivots remove their union, with the actual
all-clock ledger supplying the exact overlap term. -/
theorem actual_multi_two_test_joint_ledger {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime)
    (h2 : 2∈L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s j k : ℕ) (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (p q : P) (hp : n≤(p.val:ℝ)) (hq : n≤(q.val:ℝ)) (hj : j≤m) (hk : k≤m) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun y=> (smoothHistoryWeight hL m c y).toReal
    let C := sourceActualSolidOffset hL m c j
    let D := sourceActualSolidOffset hL m c k
    let x := normalizedFKLState b p
    let y := normalizedFKLState b q
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤ ENNReal.ofReal
       ((∑ t∈G,ρ t) - sourceResidueSingleMass G ρ C p.val x -
         sourceResidueSingleMass G ρ D q.val y + sourceFiniteJointMass G ρ C D p.val q.val x y) := by
  intro c G ρ C D x y
  let T := G.filter (fun t => C t ≡ x [MOD p.val] ∨ D t ≡ y [MOD q.val])
  have eq (A : Finset (SmoothHistory L hL m c)) :
      (∑ t∈A,smoothHistoryWeight hL m c t)=ENNReal.ofReal (∑ t∈A,ρ t) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [ENNReal.ofReal_toReal]
    rw [smoothHistoryWeight_eq_reciprocal]
    exact ENNReal.ofReal_ne_top
  have H := actual_multi_two_test_exact_gap hLP hP hL h2 m b n eta s j hn heta hLdef q hq k hk p hp hj
  dsimp only at H
  change _ ≤ (∑ t∈G,smoothHistoryWeight hL m c t)-(∑ t∈T,smoothHistoryWeight hL m c t) at H
  rw [eq G, eq T, ← ENNReal.ofReal_sub _ (Finset.sum_nonneg (fun _ _=>ENNReal.toReal_nonneg))] at H
  have e : (∑ t∈T,ρ t) = sourceResidueSingleMass G ρ C p.val x +
      sourceResidueSingleMass G ρ D q.val y - sourceFiniteJointMass G ρ C D p.val q.val x y := by
    simp only [T, Finset.sum_filter,sourceResidueSingleMass,sourceFiniteJointMass, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h₁ : C t ≡ x [MOD p.val] <;> by_cases h₂ : D t ≡ y [MOD q.val] <;>
      simp [natResidueHit,h₁,h₂]
  rw [e] at H
  convert H using 2 <;> ring

#print axioms actual_multi_two_test_exact_gap
#print axioms actual_multi_two_test_joint_ledger
end
end QuantitativePratt
