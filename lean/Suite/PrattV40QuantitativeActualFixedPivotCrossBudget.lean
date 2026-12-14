import Suite.PrattV40QuantitativeCrossLedgerGroupDegrees
import Suite.PrattV40QuantitativeActualMarkTableCoverage
import Suite.PrattV40QuantitativeActualMultiCountableContinuation
import Suite.PrattV40QuantitativeRetainedParentMarkFacts

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 760000 in
/-- The actual tolerated cross pairs of a retained pivot, across all
disjoint interval groups and full literal clock tests. -/
theorem actual_fixed_pivot_cross_prime_budget (eta : ℝ) (hη : eta < 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (P L : Finset ℕ) (hLP : L ⊆ P)
      (hP : ∀ p ∈ P,p.Prime) (hL : ∀ p ∈ L,p.Prime) (h2 : 2 ∈ L)
      (m : ℕ) (b : Pratt.PrattFKLState P) (k s J : ℕ)
      (Q : Finset ℕ) (hQ : Q ⊆ Finset.range k)
      (hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P)
      (hn : 0<n) (hW : s+J ≤ m)
      (hTop : Real.log (((1000:ℕ)^(k-1)*n:ℕ):ℝ) ≤ (5/4)*Real.log n)
      (hJ : (J:ℝ) ≤ 2*Real.log n) (hK : (k:ℝ) ≤ 2*Real.log n),
      let T := sourceTargetPrimeUnion n k
      let c := restrictFKLState hLP b
      let G (c : Pratt.PrattFKLState L) := sourceMultiVirtualFinset hL h2 m c n eta s
      let ρ (c : Pratt.PrattFKLState L) := fun t : SmoothHistory L hL m c => (smoothHistoryWeight hL m c t).toReal
      let C (c : Pratt.PrattFKLState L) (j : ℕ) := sourceActualSolidOffset hL m c j
      let hpT := fun p hp => (source_target_union_primes n k p hp).1
      let U := fun c => sourceFullSingleClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      let M := fun c => sourceFullPairClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      ∀ A : SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M,
      let R := Q.biUnion (sourceRetainedParentGroups A)
      let W := (Finset.range J).image (fun a => s+a+1)
      let F := R.product W
      let B := sourceIsParentMarkedPair hP b (M c)
      let d (i j : P×ℕ) := sourceFiniteJointMass (G c) (ρ c) (C c i.2) (C c j.2)
        i.1.val j.1.val (normalizedFKLState b i.1) (normalizedFKLState b j.1)
      (∑ i ∈ F,∑ j ∈ F,if B i.1 j.1 then d i j else 0) ≤ 1 := by
  have hR := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hR.eventually source_cross_clock_ledger_from_group_degrees,
    hR.eventually (source_actual_cross_prime_any_clock_pair eta (1/100) hη)] with n hLedger hPoint
  intro P L hLP hP hL h2 m b k s J Q hQ hT hn hW hTop hJ hK T c G ρ C hpT U M A R W F B d
  let tag (p : P) := sourceTargetGroupOf n k p.val
  let S := sourceRetainedParentGroups A
  let scale (i : ℕ) : ℝ := (((1000:ℕ)^i*n:ℕ):ℝ)
  let top := (1000:ℕ)^(k-1)*n
  have htop : (1:ℝ) ≤ top := by
    have h : 0 < top := Nat.mul_pos (pow_pos (by decide) _) hn
    exact_mod_cast Nat.succ_le_of_lt h
  have hScale (a : ℕ) : (n:ℝ) ≤ scale a := by
    have H : 1 ≤ (1000:ℕ)^a := one_le_pow₀ (by decide)
    dsimp only [scale]
    exact_mod_cast ((one_mul n).symm.le.trans (Nat.mul_le_mul_right n H))
  have hJ' : (W.card:ℝ) ≤ 2*Real.log n := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),Finset.card_range]
    exact hJ
  have hW' (j : ℕ) (hj : j ∈ W) : s ≤ j ∧ j ≤ m := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    have H := Finset.mem_range.mp ha
    omega
  have hQ' : (Q.card:ℝ) ≤ 2*Real.log n :=
    (Nat.cast_le.mpr ((Finset.card_le_card hQ).trans_eq (Finset.card_range k))).trans hK
  have ht (p : P) (hp : p ∈ R) : tag p ∈ Q ∧ p.val ∈ sourceTargetPrimeInterval n (tag p) := by
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
    have hh := source_retained_parent_groups_subset A i hi p hp
    have he : tag p = i := sourceTargetGroupOf_eq hn (Finset.mem_range.mp (hQ hi)) hh
    exact ⟨he.symm ▸ hi,he.symm ▸ hh⟩
  have hPt (p : P) (hp : p ∈ R) : p.val.Prime ∧ scale (tag p) ≤ (p.val:ℝ) ∧ p.val ≤ 2*top := by
    have hP' := mem_sourceTargetPrimeInterval.mp (ht p hp).2
    have hI := source_target_union_primes n k p.val
      (Finset.mem_biUnion.mpr ⟨tag p,hQ (ht p hp).1,(ht p hp).2⟩)
    exact ⟨hP'.1,by dsimp only [scale]; exact_mod_cast hP'.2.1.le,hI.2.2⟩
  have hG : ∀ t ∈ G c,SourceMultiContinuationBudget hL m c n eta s t :=
    fun t ht => (mem_sourceMultiVirtualFinset hL h2 m c n eta s (by exact_mod_cast hn) t).mp ht
  have hSym (p q : P) : B p q ↔ B q p :=
    sourceActualParentMarkedPair_symm (G c) (ρ c) (fun a => C c (s+a+1)) J hP hpT b p q
  have hSplit (a : ℕ) (ha : a ∈ Q) : R.filter (fun p => tag p = a) = S a :=
    source_retained_parent_group_exact n k hn Q hQ S
      (fun i hi p hp => source_retained_parent_groups_subset A i hi p hp) a ha
  have hBound (a : ℕ) (ha : a ∈ Q) : ((S a).card:ℝ) ≤ 2*scale a := by
    have H := (source_retained_parent_groups_card A a ha).2
    have HH : (sourceTargetPrimeInterval n a).card ≤ 2*(1000^a*n) := by
      unfold sourceTargetPrimeInterval
      exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    dsimp only [scale]
    exact_mod_cast H.trans HH
  apply hLedger R Q W tag scale B d (fun p hp => (ht p hp).1) (fun a _ => hScale a)
    hQ' hJ' (fun p _ q _ => hSym p q)
  · intro p hp q hq htEq
    have ha := (ht p hp).1
    have hp' : p ∈ S (tag p) := (hSplit _ ha) ▸ Finset.mem_filter.mpr ⟨hp,rfl⟩
    have hq' : q ∈ S (tag p) := (hSplit _ ha) ▸ Finset.mem_filter.mpr ⟨hq,htEq.symm⟩
    rcases lt_trichotomy p.val q.val with hh | he | hh
    · exact source_retained_parent_internal_unmarked A _ ha p q hp' hq' hh
    · have h := Subtype.ext he
      subst q
      simp [B,sourceIsParentMarkedPair]
    · exact fun h => source_retained_parent_internal_unmarked A _ ha q p hq' hp' hh ((hSym _ _).mp h)
  · intro x y
    exact sourceFiniteJointMass_swap (G c) (ρ c) (C c x.2) (C c y.2) _ _ _ _
  · intro a ha
    rw [hSplit a ha]
    exact hBound a ha
  · intro a ha e he hae q hq htag
    have hq' : q ∈ S e := (hSplit e he) ▸ Finset.mem_filter.mpr ⟨hq,htag⟩
    rw [hSplit a ha]
    exact (source_retained_parent_earlier_degree A a e ha he hae q hq').le
  · intro p hp q hq j hj l hl hB
    have hne : p.val≠q.val := by
      intro he
      have h := Subtype.ext he
      subst q
      simpa [B,sourceIsParentMarkedPair] using hB
    have hpA := hPt p hp
    have hqA := hPt q hq
    have h := hPoint L hL h2 m c (G c) j l p.val q.val (normalizedFKLState b p) (normalizedFKLState b q)
      top s htop hTop hG (hW' j hj).1 (hW' l hl).1 (hW' j hj).2 (hW' l hl).2
      hpA.1 hqA.1 hne (by exact_mod_cast hpA.2.2) (by exact_mod_cast hqA.2.2)
    have hE : 0 ≤ (2:ℝ)*Real.exp (4*(1/100)*Real.log n) := by positivity
    have he : (4:ℝ)*(1/100)=4/100 := by norm_num
    rw [← he]
    refine h.trans (div_le_div_of_nonneg_left hE ?_ ?_)
    · exact mul_pos ((by exact_mod_cast hn : (0:ℝ)<n).trans_le (hScale _))
        ((by exact_mod_cast hn : (0:ℝ)<n).trans_le (hScale _))
    · exact mul_le_mul hpA.2.1 hqA.2.1 ((by exact_mod_cast hn.le : (0:ℝ) ≤ n).trans (hScale (tag q))) (Nat.cast_nonneg _)

#print axioms actual_fixed_pivot_cross_prime_budget
end
end QuantitativePratt
