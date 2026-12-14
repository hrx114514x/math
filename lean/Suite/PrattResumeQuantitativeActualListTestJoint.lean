import Suite.PrattV40QuantitativeActualMultiCountableContinuation
import Suite.PrattV40QuantitativeActualMarkMomentLedger
import Suite.PrattV40QuantitativeSourceMultiCutoff

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact finite target exclusion for the literal countable continuation. -/
theorem actual_multi_list_test_exact_gap {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime)
    (h2 : 2∈L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s : ℕ) (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (T : List (P × ℕ)) (hT : ∀ a∈T,n≤(a.1.val:ℝ) ∧ a.2≤m) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let Hit := G.filter (fun y=>
      ∃ a∈T, Pratt.wordOffset ((smoothHistoryWord hL m c y).take a.2) ≡ normalizedFKLState b a.1 [MOD a.1.val])
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤
      (∑ y∈G,smoothHistoryWeight hL m c y)-(∑ y∈Hit,smoothHistoryWeight hL m c y) := by
  intro c G Hit
  let E (y : SmoothHistory L hL m c) :=
    ∃ a∈T, Pratt.wordOffset ((smoothHistoryWord hL m c y).take a.2) ≡ normalizedFKLState b a.1 [MOD a.1.val]
  let S := G.filter (fun y=>¬E y)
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
      rintro ⟨a,ha,hm⟩
      have hout : a.1.val∉L := by
        rw [hLdef]
        exact source_target_prime_outside_low n hn P a.1.val (hT a ha).1
      exact actual_history_offset_avoids_start hP m b x a.1 hout (hLow x hx) a.2
        (by rw [smoothHistoryWord_length]; exact (hT a ha).2) hm
  have parts : (∑ y∈Hit,smoothHistoryWeight hL m c y)+(∑ y∈S,smoothHistoryWeight hL m c y)
      = ∑ y∈G,smoothHistoryWeight hL m c y :=
    Finset.sum_filter_add_sum_filter_not G E (smoothHistoryWeight hL m c)
  have hHitFinite : (∑ y∈Hit,smoothHistoryWeight hL m c y)≠⊤ := by
    have H := ENNReal.sum_le_tsum Hit (f:=smoothHistoryWeight hL m c)
    rw [smoothHistoryLaw_total] at H
    exact ne_of_lt (lt_of_le_of_lt H (by simp))
  apply mass.trans
  rw [←parts,add_comm,ENNReal.add_sub_cancel_right hHitFinite]


/-- Sum over unordered positions, once, retaining the original target order. -/
def sourceTestPairSum {α : Type*} (J : α → α → ℝ) : List α → ℝ
  | [] => 0
  | a :: T => (T.map (J a)).sum + sourceTestPairSum J T

private def sourceTestIndicator (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable p) 1 0

@[simp] private theorem sourceTestIndicator_true : sourceTestIndicator True = 1 := by
  simp [sourceTestIndicator]
@[simp] private theorem sourceTestIndicator_false : sourceTestIndicator False = 0 := by
  simp [sourceTestIndicator]

private theorem test_bonferroni {α : Type*} (E : α → Prop) (T : List α) :
    sourceTestIndicator (∃ a∈T,E a) ≥
       (T.map (fun a => sourceTestIndicator (E a))).sum -
       sourceTestPairSum (fun a b => sourceTestIndicator (E a ∧ E b)) T := by
  classical
  have hs (S : List α) : 0 ≤ (S.map (fun a => sourceTestIndicator (E a))).sum := by
    induction S with
    | nil => simp
    | cons a S ih =>
      simp only [List.map_cons,List.sum_cons]
      by_cases ha : E a <;> simp [ha] <;> linarith
  have hp (S : List α) : 0 ≤ sourceTestPairSum (fun a b => sourceTestIndicator (E a ∧ E b)) S := by
    induction S with
    | nil => simp [sourceTestPairSum]
    | cons a S ih =>
      by_cases ha : E a
      · simpa [sourceTestPairSum,ha] using add_nonneg (hs S) ih
      · simpa [sourceTestPairSum,ha] using ih
  induction T with
  | nil => simp [sourceTestPairSum]
  | cons a T ih =>
    by_cases ha : E a
    · simp [sourceTestPairSum,ha]
      linarith only [hp T]
    · simpa [sourceTestPairSum,ha] using ih

private theorem test_list_sum_interchange {Ω α : Type*} (G : Finset Ω)
    (T : List α) (f : Ω → α → ℝ) :
    (∑ t∈G,(T.map (f t)).sum) = (T.map (fun a=>∑ t∈G,f t a)).sum := by
  induction T with
  | nil => simp
  | cons a T ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem test_list_pair_interchange {Ω α : Type*} (G : Finset Ω)
    (T : List α) (f : Ω → α → α → ℝ) :
    (∑ t∈G, sourceTestPairSum (f t) T) =
      sourceTestPairSum (fun a b=>∑ t∈G,f t a b) T := by
  induction T with
  | nil => simp [sourceTestPairSum]
  | cons a T ih =>
    simp only [sourceTestPairSum,Finset.sum_add_distrib,ih,test_list_sum_interchange]


private def sourceTestUnion {Ω α : Type*} (G : Finset Ω) (E : Ω → α → Prop) (T : List α) :=
  @Finset.filter Ω (fun t=>∃ a∈T,E t a) (fun _=>Classical.propDecidable _) G

private theorem test_weighted_bonferroni {Ω α : Type*} (G : Finset Ω)
    (ρ : Ω → ℝ) (hρ : ∀ t∈G,0≤ρ t) (E : Ω → α → Prop) (T : List α) :
    (∑ t∈sourceTestUnion G E T,ρ t) ≥
       (T.map (fun a=>∑ t∈G,ρ t * sourceTestIndicator (E t a))).sum -
       sourceTestPairSum (fun a b=>∑ t∈G,ρ t * sourceTestIndicator (E t a ∧ E t b)) T := by
  classical
  have hl (t : Ω) (r : ℝ) (f : α → ℝ) :
      r * (T.map f).sum = (T.map (fun a=>r*f a)).sum := by
    induction T with
    | nil => simp
    | cons a T ih => simp [mul_add,ih]
  have hp (S : List α) (r : ℝ) (f : α→α→ℝ) :
      r * sourceTestPairSum f S = sourceTestPairSum (fun a b=>r*f a b) S := by
    induction S with
    | nil => simp [sourceTestPairSum]
    | cons a S ih =>
      simp only [sourceTestPairSum,mul_add,ih]
      congr 1
      clear ih
      induction S with
      | nil => simp
      | cons b S ih => simp [mul_add,ih]
  rw [sourceTestUnion,Finset.sum_filter, ← test_list_sum_interchange, ← test_list_pair_interchange,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t ht
  rw [←hl t,←hp,←mul_sub]
  have h := mul_le_mul_of_nonneg_left (test_bonferroni (E t) T) (hρ t ht)
  by_cases H : ∃ a∈T,E t a <;> simpa [H] using h

theorem actual_multi_list_test_joint_ledger {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime)
    (h2 : 2∈L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s : ℕ) (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (T : List (P × ℕ)) (hT : ∀ a∈T,n≤(a.1.val:ℝ) ∧ a.2≤m) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun t=> (smoothHistoryWeight hL m c t).toReal
    let C := sourceActualSolidOffset hL m c
    let x := normalizedFKLState b
    let S := fun a : P×ℕ => sourceResidueSingleMass G ρ (C a.2) a.1.val (x a.1)
    let J := fun a d : P×ℕ =>
       sourceFiniteJointMass G ρ (C a.2) (C d.2) a.1.val d.1.val (x a.1) (x d.1)
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤
       ENNReal.ofReal ((∑ t∈G,ρ t) - (T.map S).sum + sourceTestPairSum J T) := by
  classical
  intro c G ρ C x S J
  let E := fun t (a : P×ℕ) => C a.2 t ≡ x a.1 [MOD a.1.val]
  let U := G.filter (fun t=>∃ a∈T,E t a)
  have eq (A : Finset (SmoothHistory L hL m c)) :
      (∑ t∈A,smoothHistoryWeight hL m c t)=ENNReal.ofReal (∑ t∈A,ρ t) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [ENNReal.ofReal_toReal]
    rw [smoothHistoryWeight_eq_reciprocal]
    exact ENNReal.ofReal_ne_top
  have H := actual_multi_list_test_exact_gap hLP hP hL h2 m b n eta s hn heta hLdef T hT
  dsimp only at H
  change _ ≤ (∑ t∈G,smoothHistoryWeight hL m c t)-(∑ t∈U,smoothHistoryWeight hL m c t) at H
  rw [eq G,eq U,← ENNReal.ofReal_sub _ (Finset.sum_nonneg (fun _ _=>ENNReal.toReal_nonneg))] at H
  have B := test_weighted_bonferroni G ρ (fun _ _=>ENNReal.toReal_nonneg) E T
  have JS (a d : P×ℕ) : (∑ t∈G,ρ t*sourceTestIndicator (E t a ∧ E t d))=J a d := by
    unfold J sourceFiniteJointMass
    apply Finset.sum_congr rfl
    intro t _
    by_cases ha : E t a <;> by_cases hd : E t d <;>
      simp only [E] at ha hd <;> simp [E,natResidueHit,sourceTestIndicator,ha,hd]
  have ej : (fun (a d : P×ℕ)=>∑ t∈G,ρ t*sourceTestIndicator (E t a ∧ E t d)) = J :=
    funext (fun a=>funext (JS a))
  have es : (fun (a : P×ℕ)=>∑ t∈G,ρ t*sourceTestIndicator (E t a)) = S := by
    funext a
    unfold S sourceResidueSingleMass
    apply Finset.sum_congr rfl
    intro t _
    by_cases ha : E t a <;> simp only [E] at ha <;>
      simp [E,natResidueHit,sourceTestIndicator,ha]
  have eu : sourceTestUnion G E T = U := by
    ext t
    simp [sourceTestUnion,U]
  rw [ej,es,eu] at B
  change (T.map S).sum - sourceTestPairSum J T ≤ ∑ t∈U,ρ t at B
  apply H.trans (ENNReal.ofReal_le_ofReal _)
  linarith only [B]

theorem actual_multi_list_unmarked_gap {P L : Finset ℕ}
    (hLP : L ⊆ P) (hP : ∀ p∈P,p.Prime) (hL : ∀ p∈L,p.Prime)
    (h2 : 2∈L) (m : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s : ℕ) (hn : 1<n) (heta : eta≤1/2)
    (hLdef : L=P.filter (fun p : ℕ=>(p:ℝ)≤Real.sqrt n))
    (T : List (P × ℕ)) (hT : ∀ a∈T,n≤(a.1.val:ℝ) ∧ a.2≤m) (δ : ℝ) (hδ : δ≤1/2) :
    let c := restrictFKLState hLP b
    let G := sourceMultiVirtualFinset hL h2 m c n eta s
    let ρ := fun t=> (smoothHistoryWeight hL m c t).toReal
    let C := sourceActualSolidOffset hL m c
    let x := normalizedFKLState b
    let S := fun a : P×ℕ => sourceResidueSingleMass G ρ (C a.2) a.1.val (x a.1)
    let J := fun a d : P×ℕ =>
       sourceFiniteJointMass G ρ (C a.2) (C d.2) a.1.val d.1.val (x a.1) (x d.1)
    let Λ := (T.map (fun a => 1/(a.1.val:ℝ))).sum
    (∀ a∈T,
      letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
      (⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩ : Fin a.1.val) ∉
       sourceSingleMarkDigits G a.1.val ρ (C a.2)) →
    sourceTestPairSum J T ≤ Λ/8 → δ ≤ Λ/8 →
    (∑' t : SmoothHistory P hP m b,if SourceMultiContinuationBudget hP m b n eta s t
      then smoothHistoryWeight hP m b t else 0) ≤
       ENNReal.ofReal (1-δ) := by
  intro c G ρ C x S J Λ hmark hpair hload
  let W := ∑ t∈G,ρ t
  have hW : W≤1 := actual_history_weight_real_subprobability hL m c G
  by_cases hf : W≤1/2
  · have H := actual_multi_list_test_exact_gap hLP hP hL h2 m b n eta s hn heta hLdef T hT
    dsimp only at H
    apply H.trans (tsub_le_self.trans _)
    have eq : (∑ t∈G,smoothHistoryWeight hL m c t) = ENNReal.ofReal W := by
      unfold W
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
      apply Finset.sum_congr rfl
      intro t ht
      rw [ENNReal.ofReal_toReal]
      rw [smoothHistoryWeight_eq_reciprocal]
      exact ENNReal.ofReal_ne_top
    change (∑ t∈G,smoothHistoryWeight hL m c t) ≤ _
    rw [eq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hsing (a : P×ℕ) (ha : a∈T) : (1/(a.1.val:ℝ))/4 ≤ S a := by
      letI : NeZero a.1.val := ⟨(hP _ a.1.property).ne_zero⟩
      have H := source_single_good_mark_ledger G ρ (C a.2) a.1.val
        ⟨x a.1,(normalizedFKLState_bounds hP b a.1).2⟩ (hmark a ha)
      change |S a-W*(1/(a.1.val:ℝ))|≤(1/(a.1.val:ℝ))/4 at H
      have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hf) (show 0≤1/(a.1.val:ℝ) by positivity)
      linarith only [(abs_le.mp H).1,hh]
    have hsum (U : List (P×ℕ)) (hu : ∀ a∈U,(1/(a.1.val:ℝ))/4≤S a) :
        (U.map (fun a=>1/(a.1.val:ℝ))).sum/4≤(U.map S).sum := by
      induction U with
      | nil => simp
      | cons a U ih =>
        have hhead := hu a (by simp)
        have htail := ih (fun a ha=>hu a (by simp [ha]))
        simp only [List.map_cons,List.sum_cons]
        linarith only [hhead,htail]
    have H := actual_multi_list_test_joint_ledger hLP hP hL h2 m b n eta s hn heta hLdef T hT
    dsimp only at H
    apply H.trans (ENNReal.ofReal_le_ofReal _)
    change W-(T.map S).sum+sourceTestPairSum J T ≤ 1-δ
    have HH : Λ/4≤(T.map S).sum := hsum T hsing
    linarith only [hW,HH,hpair,hload]

#print axioms actual_multi_list_unmarked_gap

#print axioms actual_multi_list_test_joint_ledger

#print axioms actual_multi_list_test_exact_gap
#print axioms test_bonferroni
end
end QuantitativePratt
