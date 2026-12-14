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
theorem actual_multi_single_test_exact_gap {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime)
    (h2 : 2∈L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s j : ℕ) (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (p : P) (hp : n≤(p.val:ℝ)) (hj : j≤m) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let Hit := G.filter (fun y=>
      Pratt.wordOffset ((smoothHistoryWord hL m c y).take j) ≡ normalizedFKLState b p [MOD p.val])
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤
      (∑ y∈G,smoothHistoryWeight hL m c y)-(∑ y∈Hit,smoothHistoryWeight hL m c y) := by
  intro c G Hit
  let E (y : SmoothHistory L hL m c) :=
    Pratt.wordOffset ((smoothHistoryWord hL m c y).take j) ≡ normalizedFKLState b p [MOD p.val]
  let S := G.filter (fun y=>¬E y)
  have hs (y) : y∈Hit ↔ y∈G ∧ E y := by simp only [Hit,Finset.mem_filter,E]
  have hnot : p.val∉L := by
    rw [hLdef]
    exact source_target_prime_outside_low n hn P p.val hp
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
      exact actual_history_offset_avoids_start hP m b x p hnot (hLow x hx) j
        (by rw [smoothHistoryWord_length]; exact hj)
  have parts : (∑ y∈Hit,smoothHistoryWeight hL m c y)+(∑ y∈S,smoothHistoryWeight hL m c y)
      = ∑ y∈G,smoothHistoryWeight hL m c y :=
    Finset.sum_filter_add_sum_filter_not G E (smoothHistoryWeight hL m c)
  have hHitFinite : (∑ y∈Hit,smoothHistoryWeight hL m c y)≠⊤ := by
    have H := ENNReal.sum_le_tsum Hit (f:=smoothHistoryWeight hL m c)
    rw [smoothHistoryLaw_total] at H
    exact ne_of_lt (lt_of_le_of_lt H (by simp))
  apply mass.trans
  rw [←parts,add_comm,ENNReal.add_sub_cancel_right hHitFinite]

/-- One genuine test with an unmarked pivot residue already forces a
nontrivial continuation gap. The only input is the original single
mark criterion. Neither pair correlations nor any tail is assumed. -/
theorem actual_multi_one_unmarked_test_probability {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime)
    (h2 : 2∈L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s j : ℕ) (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (p : P) (hp : n≤(p.val:ℝ)) (hj : j≤m) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun y=> (smoothHistoryWeight hL m c y).toReal
    let C := sourceActualSolidOffset hL m c j
    letI hz : NeZero p.val := ⟨(hP _ p.property).ne_zero⟩
    let x : Fin p.val := ⟨normalizedFKLState b p,(normalizedFKLState_bounds hP b p).2⟩
    x ∉ sourceSingleMarkDigits G p.val ρ C →
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤ ENNReal.ofReal (1-1/(4*(p.val:ℝ))) := by
  intro c G ρ C Z H
  letI : NeZero p.val := ⟨(hP _ p.property).ne_zero⟩
  let Hit := G.filter (fun y=>C y ≡ normalizedFKLState b p [MOD p.val])
  let W := ∑ y∈G,ρ y
  let S := ∑ y∈Hit,ρ y
  have hW : W≤1 := actual_history_weight_real_subprobability hL m c G
  have hS : 0≤S := Finset.sum_nonneg (fun _ _=>ENNReal.toReal_nonneg)
  have p0 : 0<(p.val:ℝ) := by exact_mod_cast (hP _ p.property).pos
  have p2 : 2≤(p.val:ℝ) := by exact_mod_cast (hP _ p.property).two_le
  have V := source_single_good_mark_ledger G ρ C p.val Z H
  have he : sourceResidueSingleMass G ρ C p.val Z.val=S := by
    simp only [sourceResidueSingleMass,natResidueHit,S,Hit,Finset.sum_filter]
    change (∑ y∈G,ρ y*(if C y ≡ normalizedFKLState b p [MOD p.val] then (1:ℝ) else 0)) =
       ∑ y∈G,if C y ≡ normalizedFKLState b p [MOD p.val] then ρ y else 0
    apply Finset.sum_congr rfl
    intro y _
    split <;> simp
  rw [he] at V
  change |S-W*(1/(p.val:ℝ))|≤(1/(p.val:ℝ))/4 at V
  have D : W-S≤1-1/(4*(p.val:ℝ)) := by
    by_cases h : W≤1/2
    · have T : 1/(4*(p.val:ℝ))≤1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith only [h,hS,T]
    · have K := (abs_le.mp V).1
      have T : (1/2:ℝ)*(1/(p.val:ℝ))≤W*(1/(p.val:ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)
      have Q : (1/(p.val:ℝ))/4=1/(4*(p.val:ℝ)) := by field_simp <;> ring
      linarith only [K,T,hW,Q]
  have eq (A : Finset (SmoothHistory L hL m c)) :
      (∑ y∈A,smoothHistoryWeight hL m c y)=ENNReal.ofReal (∑ y∈A,ρ y) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
    apply Finset.sum_congr rfl
    intro y hy
    rw [ENNReal.ofReal_toReal]
    rw [smoothHistoryWeight_eq_reciprocal]
    exact ENNReal.ofReal_ne_top
  have E := actual_multi_single_test_exact_gap hLP hP hL h2 m b n eta s j hn heta hLdef p hp hj
  dsimp only at E
  change _ ≤ (∑ y∈G,smoothHistoryWeight hL m c y)-(∑ y∈Hit,smoothHistoryWeight hL m c y) at E
  rw [eq G,eq Hit,←ENNReal.ofReal_sub _ hS] at E
  exact E.trans (ENNReal.ofReal_le_ofReal D)

#print axioms actual_multi_single_test_exact_gap
#print axioms actual_multi_one_unmarked_test_probability
end
end QuantitativePratt
