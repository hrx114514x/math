import Suite.MatroidV22SparseExactEndpoint
import Suite.MatroidV22SparseMixedTransfer

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B V : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype V]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq V] [Nonempty C] [Nonempty V]

/-- A resolved color block is refined by the chosen right representative;
unchanged blocks are retained as a single genuine matroid summand. -/
theorem sparse_resolved_copy_model
    (part : C→E→B) (r : C×B→Finset E→ℕ) (slot : C→E→V)
    (hr : FiniteRankAxioms r) (retained : C→B→Prop)
    (hSlot : ∀ c b,¬retained c b → ∀ S,r (c,b) S=(S.image (slot c)).card)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1)
    (hCount : ∀ e,(((Finset.univ : Finset C).filter (fun c => retained c (part c e))).card:ℝ)≤
      (Fintype.card C:ℝ)/1000) :
    ∃ M : SparseExactModel E C (B×Option V), ∀ c S,M.r c S=sparseDirectRank part r c S := by
  classical
  let p (c : C) (e : E) : B×Option V :=
    (part c e,if retained c (part c e) then none else some (slot c e))
  let R (i : C×(B×Option V)) (S : Finset E) :=
    match i.2.2 with
    | none => r (i.1,i.2.1) S
    | some _ => if S.Nonempty then 1 else 0
  have hSimple : FiniteRankAxioms (fun (_ : Unit) (S : Finset E) => if S.Nonempty then 1 else 0) := by
    have hh := sparse_resolved_slot_rank_axioms (fun (_ : E) => ())
    have hEq (S : Finset E) : (S.image (fun _ => ())).card=(if S.Nonempty then 1 else 0) := by
      by_cases h : S.Nonempty
      · obtain ⟨e,he⟩ := h
        have hS : S.image (fun (_ : E) => ())={()} := by
          ext a
          cases a
          exact ⟨fun _ => Finset.mem_singleton_self _,fun _ => Finset.mem_image.mpr ⟨e,he,rfl⟩⟩
        have hNon : S.Nonempty := ⟨e,he⟩
        simp [hS,hNon]
      · have hS := Finset.not_nonempty_iff_eq_empty.mp h
        simp [hS]
    have hM : (fun (_ : Unit) (S : Finset E) => (S.image (fun _ => ())).card)=
        (fun (_ : Unit) (S : Finset E) => if S.Nonempty then 1 else 0) := by
      funext i S
      exact hEq S
    exact hM ▸ hh
  have hR : FiniteRankAxioms R := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro ⟨c,b,o⟩; cases o <;> simp [R,hr.zero,hSimple.zero]
    · rintro ⟨c,b,o⟩ S; cases o <;> simpa [R] using (by
        first | exact hr.cardLe (c,b) S | exact hSimple.cardLe () S)
    · rintro ⟨c,b,o⟩ e; cases o <;> simp [R,hr.singleton]
    · rintro ⟨c,b,o⟩ S T hh; cases o
      · exact hr.mono (c,b) hh
      · exact hSimple.mono () hh
    · rintro ⟨c,b,o⟩ S T; cases o
      · exact hr.submod (c,b) S T
      · exact hSimple.submod () S T
  have hSum (c : C) (S : Finset E) : sparseDirectRank p R c S=sparseDirectRank part r c S := by
    unfold sparseDirectRank
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    let U := S.filter (fun e => part c e=b)
    by_cases hb : retained c b
    · rw [Finset.sum_eq_single (none:Option V)]
      · have hU : S.filter (fun e => p c e=(b,none))=U := by
          ext e
          simp only [Finset.mem_filter,U,p,Prod.mk.injEq]
          constructor
          · exact fun h => ⟨h.1,h.2.1⟩
          · rintro ⟨he,hb'⟩
            exact ⟨he,hb',by rw [hb',if_pos hb]⟩
        rw [hU]
      · intro t _ hne
        have hU : S.filter (fun e => p c e=(b,t))=∅ := by
          ext e
          simp only [Finset.mem_filter,p,Prod.mk.injEq,Finset.not_mem_empty,iff_false]
          rintro ⟨he,hb',ht⟩
          rw [hb',if_pos hb] at ht
          exact hne ht.symm
        rw [hU]
        cases t <;> simp [R,hr.zero]
      · simp
    · rw [hSlot c b hb]
      have hN : S.filter (fun e => p c e=(b,none))=∅ := by
        ext e
        simp only [Finset.mem_filter,p,Prod.mk.injEq,Finset.not_mem_empty,iff_false]
        rintro ⟨he,hb',ht⟩
        rw [hb',if_neg hb] at ht
        contradiction
      rw [Fintype.sum_option,hN]
      simp only [R,hr.zero,zero_add]
      have hImage (v : V) : (S.filter (fun e => p c e=(b,some v))).Nonempty ↔ v∈U.image (slot c) := by
        constructor
        · rintro ⟨e,he⟩
          have hh := Finset.mem_filter.mp he
          have hp : part c e=b ∧ (if retained c (part c e) then none else some (slot c e))=some v := by
            simpa only [p,Prod.mk.injEq] using hh.2
          have hslot := hp.2
          rw [hp.1,if_neg hb] at hslot
          exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨hh.1,hp.1⟩,Option.some.inj hslot⟩
        · intro he
          obtain ⟨e,he,hv⟩ := Finset.mem_image.mp he
          have hh := Finset.mem_filter.mp he
          refine ⟨e,Finset.mem_filter.mpr ⟨hh.1,Prod.ext hh.2 ?_⟩⟩
          change (if retained c (part c e) then none else some (slot c e))=some v
          rw [hh.2,if_neg hb,hv]
      simp_rw [hImage]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_ofNat]
      apply congrArg Finset.card
      ext a
      simp [U]
  have hSparse (e : E) : ((Finset.univ.filter (fun i : C×(B×Option V) =>
      p i.1 e=i.2 ∧ ¬sparseActualOrdinary p R i)).card:ℝ)≤(Fintype.card C:ℝ)/1000 := by
    let W := Finset.univ.filter (fun i : C×(B×Option V) => p i.1 e=i.2 ∧ ¬sparseActualOrdinary p R i)
    have hInj : Set.InjOn Prod.fst (↑W : Set (C×(B×Option V))) := by
      intro a ha b hb hc
      exact Prod.ext hc (((Finset.mem_filter.mp ha).2.1).symm.trans (hc.symm ▸ (Finset.mem_filter.mp hb).2.1))
    have hSub : W.image Prod.fst⊆Finset.univ.filter (fun c => retained c (part c e)) := by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      have he := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      apply Classical.byContradiction
      intro h
      apply he.2
      have hj : i.2.2=some (slot i.1 e) := by
        have hh := congrArg Prod.snd he.1
        dsimp [p] at hh
        rw [if_neg h] at hh
        exact hh.symm
      simp only [sparseActualOrdinary,R,hj]
      split <;> omega
    have hh := Finset.card_le_card hSub
    rw [Finset.card_image_of_injOn hInj] at hh
    exact (by exact_mod_cast hh : (W.card:ℝ)≤_).trans (hCount e)
  let M : SparseExactModel E C (B×Option V) :=
    ⟨sparseDirectRank p R,sparse_direct_rank_axioms p R hR,p,R,fun _ _ => rfl,
      hR.zero,fun i _ _ h => hR.mono i h,hR.submod,hR.cardLe,hSparse⟩
  exact ⟨M,hSum⟩

#print axioms sparse_resolved_copy_model
end
end MatroidBounds
