import Suite.MatroidV22SparseNoPlaneEndpoint
import Suite.MatroidV22SparseMixedTransfer

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B V : Type} [Fintype E] [Fintype C] [Fintype B] [Fintype V]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq V] [Nonempty C] [Nonempty V]

/-- A resolved color block is refined by the chosen right representative;
unchanged blocks are retained as a single genuine matroid summand. -/
theorem sparse_resolved_copy_no_plane_objective
    (part : C→E→B) (r : C×B→Finset E→ℕ) (slot : C→E→V)
    (hr : FiniteRankAxioms r) (retained : C→B→Prop)
    (hSlot : ∀ c b,¬retained c b → ∀ S,r (c,b) S=(S.image (slot c)).card)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1) (hNo : ¬HasFiniteProjectivePlane d)
    (hCount : ∀ e,(((Finset.univ : Finset C).filter (fun c => retained c (part c e))).card:ℝ)≤
      (Fintype.card C:ℝ)/1000)
    (y q : E→ℝ) (hy : ∀ e,0≤y e) (hFeas : ∀ c S,rankLoad y S≤sparseDirectRank part r c S) :
    ∃ T : Finset E,(∀ c,sparseDirectRank part r c T=T.card) ∧
      (∑ e : E,q e*y e)≤((d:ℝ)-1/(1000*((d:ℝ)+1)))*rankLoad q T := by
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
  have hy' : y∈commonRankSet M.r := ⟨hy,fun c S => by
    change rankLoad y S≤sparseDirectRank p R c S
    rw [hSum]
    exact hFeas c S⟩
  let β := (d:ℝ)-1/(1000*((d:ℝ)+1))
  obtain ⟨w,hw,hMargEq⟩ := sparse_exact_no_plane_gap M d hd hK hNo y hy'
  have hMarg (a : E) : Critical.marginal w a=y a/β := hMargEq a
  let m := (Finset.univ : Finset (Finset E)).filter (commonRankIndependent M.r)
  have hM : m.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun c => by simp [M.hr.zero]⟩⟩
  obtain ⟨T,hT,hOpt⟩ := Finset.exists_max_image m (rankLoad q) hM
  have hT' := (Finset.mem_filter.mp hT).2
  have hExp : (∑ S : Finset E,w S*rankLoad q S)≤rankLoad q T := by
    calc
      _ ≤ ∑ S : Finset E,w S*rankLoad q T := Finset.sum_le_sum (fun S _ => by
        by_cases h : 0<w S
        · exact mul_le_mul_of_nonneg_left (hOpt S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw.2.2 S h⟩)) (hw.1 S)
        · have hh : w S=0 := le_antisymm (le_of_not_gt h) (hw.1 S)
          simp [hh])
      _ = _ := by rw [← Finset.sum_mul,hw.2.1,one_mul]
  have hE : (∑ S : Finset E,w S*rankLoad q S)=∑ a : E,q a*(y a/β) := by
    change (∑ S : Finset E,w S*Critical.matchingScore q S)=_
    rw [Critical.mean_matchingScore]
    unfold Critical.objective
    simp only [hMarg]
  rw [hE] at hExp
  have hβ : 0<β := by
    have hd' : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
    have ht : 0<1000*((d:ℝ)+1) := by positivity
    have hh : (1:ℝ)/(1000*((d:ℝ)+1))≤1 := (div_le_iff₀ ht).mpr (by linarith)
    dsimp [β]
    linarith
  simp only [← mul_div_assoc,← Finset.sum_div] at hExp
  exact ⟨T,fun c => (hSum c T).symm.trans (hT' c),(div_le_iff₀ hβ).mp hExp |>.trans_eq (mul_comm _ _)⟩

/-- Exact Sparse Theorem 6(2), weighted form: the copy reduction now
calls the checked sparse endpoint on the actual slot-refined ranks. -/
theorem sparse_mixed_transversal_no_plane_weighted
    (part : C → E → B) (r : C × B → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (retained : C → B → Prop) (reserved : C) (hReserved : ∀ b,retained reserved b)
    (adj : C → B → E → V → Prop)
    (hMatch : ∀ c b, ¬retained c b → ∀ S, (∀ e∈S,part c e=b) →
      (r (c,b) S=S.card ↔ ∃ a : E → Option V, Set.InjOn a (↑S : Set E) ∧
        ∀ e∈S, ∃ v,a e=some v ∧ adj c b e v))
    (x q : E → ℝ) (hx : ∀ e,0<x e)
    (hFeas : ∀ c A,rankLoad x A≤sparseDirectRank part r c A)
    (d : ℕ) (hd : 10^10≤d+1) (hK : Fintype.card C=d+1) (hNo : ¬HasFiniteProjectivePlane d)
    (m : ℕ) (hm : (m:ℝ)≤(Fintype.card C:ℝ)/1000)
    (hCount : ∀ e,((Finset.univ : Finset C).filter (fun c => retained c (part c e))).card≤m) :
    ∃ S : Finset E,(∀ c,sparseDirectRank part r c S=S.card) ∧
      (∑ e : E,q e*x e)≤((d:ℝ)-1/(1000*((d:ℝ)+1)))*rankLoad q S := by
  apply sparse_mixed_transversal_summands_reduction part r hr retained reserved hReserved adj hMatch
    x q hx hFeas ((d:ℝ)-1/(1000*((d:ℝ)+1))) m hCount
  intro F _ _ part' rc slot hRc hSlot hN y price hY hFea
  apply sparse_resolved_copy_no_plane_objective part' rc slot hRc retained hSlot d hd hK hNo
      _ y price (fun f => (hY f).le) hFea
  intro a
  exact (by exact_mod_cast hN a : (((Finset.univ : Finset C).filter (fun c =>
    retained c (part' c a))).card:ℝ)≤m).trans hm

#print axioms sparse_resolved_copy_no_plane_objective
#print axioms sparse_mixed_transversal_no_plane_weighted
end
end MatroidBounds
