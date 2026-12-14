import Suite.MatroidV10OneThirdEqThree

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Fintype E] [Fintype C] [Nonempty C]

/-- Actual Part II Eq. (3) from the rank-one ledger and fully clipped
    global half-price atlas. -/
theorem rigidity_actual_slot_charge_with_deficits
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q x : E → ℝ)
    (qx : ∀ e, 0 < q e) (hx : x ∈ commonRankSet r)
    (S P : Finset E) (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (c₀ c₁ : C) (hc : c₀ ≠ c₁) (hk : 1 < Fintype.card C)
    (n : C → ℕ) (part : ∀ c, E → Fin (n c+1))
    (localRank : ∀ c, Fin (n c+1) → Finset E → ℕ)
    (hd : ∀ c A, r c A = ∑ b : Fin (n c+1), localRank c b (A.filter (fun e => part c e=b)))
    (h0 : ∀ c b, localRank c b ∅ = 0)
    (hcard : ∀ c b F, localRank c b F ≤ F.card)
    (hmono : ∀ c b ⦃U W⦄, U ⊆ W → localRank c b U ≤ localRank c b W)
    (hsimple : ∀ c f, f ∈ P → ∀ F : Finset E,
      (∀ a ∈ F, part c a = part c f) → localRank c (part c f) F ≤ 1)
    (hUnit : ∀ c f, f ∈ P → rankLoad x (oneThirdSlot n part f c) = 1)
    (kept : E → Option E)
    (hKept : ∀ e f, kept e = some f → f ∈ S∩P ∧
      (e=f ∨ ∃ u : HalfPriceClient r q S f, u.item=e))
    (hSel : ∀ e ∈ S∩P, kept e = some e)
    (hSelNo : ∀ e ∈ S, e∉P → kept e=none)
    (y : E → ℝ)
    (hClip : rankLoad x ((S∩P).biUnion (groupOfPivot kept)) -
      rankLoad y ((S∩P).biUnion (groupOfPivot kept)) ≤
        ∑ c : C, ((S.card : ℝ)-rankLoad x (actualRankClosure (r c) S))) :
    let d := (Fintype.card C : ℝ)-1
    let cover := fun (_ : Unit) c => actualRankClosure (r c) S
    (∑ f ∈ S∩P, (1-d*x f)) + (∑ f ∈ S∩P, (d-rankLoad y (groupOfPivot kept f))) ≤ closureSlack x (fun _ : Unit => S) cover () +
      ∑ e ∈ Finset.univ \ S, x e*((goodBlockingColors r P S e).card - (retainedNat kept e : ℝ)) := by
  classical
  dsimp only
  let k := (Fintype.card C : ℝ)
  let d := k-1
  let A := S∩P
  let slot := oneThirdSlot n part
  let cover := fun (_ : Unit) c => actualRankClosure (r c) S
  let slack := closureSlack x (fun _ : Unit => S) cover ()
  have hSl (f : E) (hf : f∈A) (c : C) : slot f c ∩ S = {f} :=
    one_third_selected_is_singleton_in_own_slot r hr P n part localRank hd h0 hcard hmono
      hsimple S hS f hf c
  have hLedger := one_third_selected_slot_ledger x S P slot
    (fun f hf c => hUnit c f (Finset.mem_inter.mp hf).2) hSl
  have hCnt (e : E) : (((S∩P).product (Finset.univ : Finset C)).filter
      (fun a => e ∈ slot a.1 a.2)).card = (goodBlockingColors r P S e).card :=
    one_third_parallel_incidence_count r hr P n part localRank hd h0 hcard hmono hsimple S hS e
  simp_rw [hCnt] at hLedger
  have hslack : (∑ c : C, ((S.card : ℝ)-rankLoad x (actualRankClosure (r c) S))) = slack := by
    simp [slack,closureSlack,cover,Finset.sum_sub_distrib,rankLoad,nsmul_eq_mul]
  rw [hslack] at hClip
  have hG : (∑ f ∈ A, rankLoad x (groupOfPivot kept f)) -
      (∑ f ∈ A, rankLoad y (groupOfPivot kept f)) ≤ slack := by
    simp only [rankLoad,← Finset.sum_biUnion (groupOfPivot_disjoint kept A)]
    exact hClip
  have hGroup : (∑ f ∈ A, rankLoad x (groupOfPivot kept f)) =
      rankLoad x A + ∑ e ∈ Finset.univ \ S, x e*(retainedNat kept e : ℝ) := by
    have hGroupU : A.biUnion (groupOfPivot kept) =
        A ∪ ((Finset.univ \ S).filter (fun e => kept e ≠ none)) := by
      ext e
      constructor
      · intro h
        obtain ⟨f,hA,hf⟩ := Finset.mem_biUnion.mp h
        have hf' := (Finset.mem_filter.mp hf).2
        by_cases he : e∈S
        · have heP : e∈P := by
            apply Classical.byContradiction
            intro h
            rw [hSelNo e he h] at hf'
            cases hf'
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he,heP⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,he⟩,by rw [hf']; simp⟩)
      · intro h
        rcases Finset.mem_union.mp h with hA | h
        · exact Finset.mem_biUnion.mpr ⟨e,hA,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSel e hA⟩⟩
        · have hN := (Finset.mem_filter.mp h).2
          cases he : kept e with
          | none => exact (hN he).elim
          | some f => exact Finset.mem_biUnion.mpr ⟨f,(hKept e f he).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    have hDis : Disjoint A ((Finset.univ \ S).filter (fun e => kept e ≠ none)) :=
      Finset.disjoint_left.mpr (fun e he h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
        (Finset.mem_inter.mp he).1)
    change (∑ f ∈ A, ∑ e ∈ groupOfPivot kept f,x e) = _
    rw [← Finset.sum_biUnion (groupOfPivot_disjoint kept A),hGroupU,Finset.sum_union hDis,Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : kept e=none <;> simp [retainedNat,he]
  rw [hGroup] at hG
  have hCard : (∑ f ∈ A, (k-d*x f)) =
      (A.card : ℝ)*d + ∑ f ∈ A, (1-d*x f) := by
    have hconst : (∑ _f ∈ A, d) = (A.card : ℝ)*d := by
      simp [nsmul_eq_mul]
    rw [← hconst,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    dsimp [d]
    ring
  change (∑ f ∈ A,(k-d*x f)) = _ at hLedger
  rw [hCard] at hLedger
  change (∑ f ∈ A,(1-d*x f)) + (∑ f ∈ A,(d-rankLoad y (groupOfPivot kept f))) ≤ slack + _
  have hD : (∑ f ∈ A,(d-rankLoad y (groupOfPivot kept f))) =
      (A.card : ℝ)*d-(∑ f ∈ A,rankLoad y (groupOfPivot kept f)) := by
    simp [Finset.sum_sub_distrib,nsmul_eq_mul]
  rw [hD]
  change (A.card : ℝ)*d + (∑ f ∈ A,(1-d*x f)) = rankLoad x A + _ at hLedger
  simp only [mul_sub,Finset.sum_sub_distrib] at hLedger ⊢
  linarith only [hLedger,hG]

#print axioms rigidity_actual_slot_charge_with_deficits
end
end MatroidBounds
