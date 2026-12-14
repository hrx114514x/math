import Suite.MatroidV22RainbowActualAnchors
import Suite.MatroidV10PairExchange

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparseRainbowExtraBlockMass (r : C→Finset E→ℕ) (S : Finset E) (x : E→ℝ) : ℝ :=
  ∑ a∈(Finset.univ : Finset E)\S,(((sparseBlockedColors r S a).card-1:ℕ):ℝ)*x a

def sparseRainbowAnchorDeficit
    (r : C→Finset E→ℕ) (part : C→E→B) (ord : C×B→Prop)
    (S : Finset E) (x w q : E→ℝ) : ℝ :=
  ∑ i∈sparseOrdinaryRows part ord S,(1-x i.1-rankLoad w
    (sparseRainbowAnchorRow r part ord S q i.1 i.2))

/-- Deterministic part of the rainbow anchor charge. Selected pivots
are not charged as multiply blocked clients. Equal-price single
blockers are precisely the actual anchor rows, and each is clipped
at most once. -/
theorem sparse_rainbow_actual_anchor_deficit
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (S : Finset E) (hS : commonRankIndependent r S)
    (x w q : E→ℝ) (hx : x∈commonRankSet r) (hw : ∀ e,0≤w e ∧ w e≤x e)
    (hOpt : ∀ T,commonRankIndependent r T → rankLoad q T≤rankLoad q S) :
    let ord := sparseActualOrdinary part loc
    sparseRainbowAnchorDeficit r part ord S x w q≤
      sparseOrdinarySlack part ord S x+2*sparseRainbowExtraBlockMass r S x+
      rankLoad (sparsePricePressure part ord x (fun f a => q a<q f)) S+
      (rankLoad x Finset.univ-rankLoad w Finset.univ) := by
  classical
  dsimp only
  let ord := sparseActualOrdinary part loc
  let F := sparseOrdinaryRows part ord S
  let fib (i : E×C) := sparseOrdinaryFiber part ord i.2 i.1
  let deg (a : E) := (sparseBlockedColors r S a).card
  let row (i : E×C) := sparseRainbowAnchorRow r part ord S q i.1 i.2
  let extra (i : E×C) := (fib i).filter (fun a => a∉S ∧ 2≤deg a)
  let cheap (i : E×C) := (fib i).filter (fun a => q a<q i.1)
  let δ (a : E) := x a-w a
  have hδ (a : E) : 0≤δ a := sub_nonneg.mpr (hw a).2
  have hOrd (c : C) (b : B) (h : ord (c,b)) (T : Finset E) (hT : ∀ a∈T,part c a=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun e => part c e=b) from
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans h
  have hP (i : E×C) (hi : i∈F) : i.1∈S := (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1
  have hMem (i : E×C) (hi : i∈F) (a : E) (ha : a∈fib i) :
      a=i.1 ∨ a∈extra i ∨ a∈cheap i ∨ a∈row i := by
    have hf := hP i hi
    by_cases hAS : a∈S
    · have hRef : a∈sparseOrdinaryFiber part ord i.2 a :=
        (sparse_mem_ordinary_fiber part ord i.2 a a).mpr
          ⟨(sparse_mem_ordinary_fiber part ord i.2 a i.1).mp ha |>.2.symm ▸
            ((sparse_mem_ordinary_fiber part ord i.2 a i.1).mp ha).1,rfl⟩
      exact Or.inl (sparse_ordinary_rows_unique_per_color r hr part loc hR h0 ord hOrd S hS
        i.2 a i.1 hAS hf a hRef ha)
    have hc := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ord hOrd S i.2 i.1 hf a ha
    have hC : 0<deg a := Finset.card_pos.mpr ⟨i.2,hc⟩
    by_cases hM : 2≤deg a
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨ha,hAS,hM⟩))
    by_cases hq : q a<q i.1
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨ha,hq⟩)))
    have h₁ : deg a=1 := by omega
    have hlarge : ¬ q i.1<q a := by
      intro hprice
      have hsp := (sparse_mem_ordinary_fiber part ord i.2 a i.1).mp ha
      have hSub : ∀ b∈({i.1,a}:Finset E),part i.2 b=part i.2 i.1 := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · rfl
        · rw [Finset.mem_singleton.mp hb,hsp.2]
      have hh := (direct_sum_same_part_rank (part i.2) (fun b => loc (i.2,b)) (r i.2) (hR i.2)
        (fun b => h0 (i.2,b)) _ _ hSub).trans_le (hOrd _ _ hsp.1 _ hSub)
      obtain ⟨c,hc',hR'⟩ := cheaper_parallel_pivot_forces_another_blocker r q
        (hr.mono) (hr.submod) (hr.cardLe) (hr.step) S i.1 a i.2 hf hAS hS
        ⟨hr.singleton _ _,hr.singleton _ _,hh⟩ hprice hOpt
      have hmono := hr.mono c (Finset.subset_insert a S)
      have hEq : r c (insert a S)=r c S := by have hI := hS c; omega
      have hC : c∈sparseBlockedColors r S a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq⟩⟩
      exact hc' (Finset.card_le_one.mp h₁.le _ hC _ hc)
    exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨ha,hAS,le_antisymm (le_of_not_gt hlarge) (le_of_not_gt hq),h₁⟩)))
  have hPoint (i : E×C) (hi : i∈F) :
      1-x i.1-rankLoad w (row i)≤1-rankLoad x (fib i)+rankLoad x (extra i)+
        rankLoad x (cheap i)+rankLoad δ (row i) := by
    have hSub : fib i⊆{i.1}∪extra i∪cheap i∪row i := by
      intro a ha
      rcases hMem i hi a ha with h|h|h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    have hM := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hSub (fun a _ _ => hx.1 a)
    change rankLoad x (fib i)≤rankLoad x ({i.1}∪extra i∪cheap i∪row i) at hM
    have hB := (rank_load_union_le x hx.1 ({i.1}∪extra i∪cheap i) (row i))
    have hC := (rank_load_union_le x hx.1 ({i.1}∪extra i) (cheap i))
    have hD := (rank_load_union_le x hx.1 {i.1} (extra i))
    have hf : rankLoad x {i.1}=x i.1 := by simp [rankLoad]
    have hδ' : rankLoad δ (row i)=rankLoad x (row i)-rankLoad w (row i) :=
      Finset.sum_sub_distrib
    linarith only [hM,hB,hC,hD,hf,hδ']
  have hMulti : (∑ i∈F,rankLoad x (extra i))≤2*sparseRainbowExtraBlockMass r S x := by
    let U := (Finset.univ : Finset E)\S
    let hit (i : E×C) (a : E) := a∈extra i
    let count (a : E) := (F.filter (fun i => hit i a)).card
    have hCount (a : E) : count a≤deg a := by
      have h' := sparse_true_ordinary_multiplicity r hr part loc hR h0 ord hOrd S hS F hP hit a
        (fun _ _ ha => (Finset.mem_filter.mp ha).1)
      convert h' using 2 <;> (ext i; simp only [Finset.mem_filter])
    have h0' (a : E) (ha : a∉U) : count a=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i he
      exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2.1⟩)
    have hVan (a : E) (h : deg a=1) : ¬0<count a := by
      intro hp
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
      have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2.2
      omega
    have hh := sparse_client_multi_or_single_bound U deg count x hx.1 ∅ hCount h0'
      (fun a _ h hp => False.elim (hVan a h hp))
    have hFI (i : E×C) : Finset.univ.filter (hit i)=extra i := by ext a; simp [hit]
    have hBase := sparse_real_client_incidence_sum F hit x
    have hE : (∑ i∈F,rankLoad x (extra i))=∑ i∈F,rankLoad x (Finset.univ.filter (hit i)) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ext a
      simp [hit]
    have hE' : (∑ i∈F,rankLoad x (extra i))=∑ a : E,((count a:ℝ)*x a) := by
      refine (Eq.trans ?_ hBase).trans (Finset.sum_congr rfl (fun a _ => ?_))
      · apply Finset.sum_congr rfl
        intro i _
        apply congrArg (rankLoad x)
        ext a
        simp [hit]
      · apply congrArg (fun n : ℕ => (n:ℝ)*x a)
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter]
    rw [hE']
    simpa only [Finset.inter_empty,rankLoad,Finset.sum_empty,add_zero] using hh
  have hClip : (∑ i∈F,rankLoad δ (row i))≤rankLoad δ Finset.univ := by
    let hit (i : E×C) (a : E) := a∈row i
    have hFI (i : E×C) : Finset.univ.filter (hit i)=row i := by ext a; simp [hit]
    have hh := (sparse_true_ordinary_count_excluding_noncontacts r hr part loc hR h0 ord hOrd S hS F hP hit
      (fun _ _ _ ha => (Finset.mem_filter.mp ha).1) δ hδ).1 Finset.univ
      (fun _ _ _ ha => ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.2.2⟩)
    have hE : (∑ i∈F,rankLoad δ (row i))=∑ i∈F,rankLoad δ (Finset.univ.filter (hit i)) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ext a
      simp [hit]
    rw [hE]
    convert hh using 3 <;> (ext a; simp only [Finset.mem_filter])
  have hCheap : (∑ i∈F,rankLoad x (cheap i))=
      rankLoad (sparsePricePressure part ord x (fun f a => q a<q f)) S := by
    have hFilter : (∑ i∈F,rankLoad x (cheap i))=∑ i∈S.product (Finset.univ : Finset C),rankLoad x (cheap i) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hn
      have hno : ¬ord (i.2,part i.2 i.1) := fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
      simp [cheap,fib,sparseOrdinaryFiber,hno,rankLoad]
    exact hFilter.trans (Finset.sum_product S (Finset.univ : Finset C) (fun i => rankLoad x (cheap i)))
  have h := Finset.sum_le_sum hPoint
  simp only [Finset.sum_add_distrib] at h
  rw [hCheap] at h
  have hE : rankLoad δ Finset.univ=rankLoad x Finset.univ-rankLoad w Finset.univ :=
    Finset.sum_sub_distrib
  rw [hE] at hClip
  change sparseRainbowAnchorDeficit r part ord S x w q≤
    sparseOrdinarySlack part ord S x+2*sparseRainbowExtraBlockMass r S x+_+_
  change sparseRainbowAnchorDeficit r part ord S x w q≤sparseOrdinarySlack part ord S x+
    (∑ i∈F,rankLoad x (extra i))+_+(∑ i∈F,rankLoad δ (row i)) at h
  linarith only [h,hMulti,hClip]

#print axioms sparse_rainbow_actual_anchor_deficit
end
end MatroidBounds
