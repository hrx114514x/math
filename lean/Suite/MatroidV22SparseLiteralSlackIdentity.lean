import Suite.MatroidV22SparseLowPivotCharge
import Suite.MatroidV10SparseOrdinaryClosure

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparseActualOrdinary (part : C→E→B) (loc : C×B→Finset E→ℕ) (p : C×B) : Prop :=
  loc p (Finset.univ.filter (fun e => part p.1 e=p.2))≤1

theorem sparse_literal_residual_closure_slack
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃A B⦄,A⊆B → loc p A≤loc p B)
    (P : Finset E) (hP : ∀ c,r c P=P.card) (x : E→ℝ) :
    sparseLiteralSlack part loc x P=
    (∑ c : C,((P.card:ℝ)-rankLoad x (actualRankClosure (r c) P)))-
      sparseOrdinarySlack part (sparseActualOrdinary part loc) P x := by
  classical
  let dom (p : C×B) := (Finset.univ : Finset E).filter (fun e => part p.1 e=p.2)
  let pick (p : C×B) := P.filter (fun e => part p.1 e=p.2)
  let close (p : C×B) := actualRankClosure (loc p) (pick p)∩dom p
  let slack (p : C×B) := (loc p (pick p):ℝ)-rankLoad x (close p)
  let ord := sparseActualOrdinary part loc
  have hOrd (c : C) (b : B) (ho : ord (c,b)) (T : Finset E) (hT : ∀ e∈T,part c e=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆dom (c,b) from
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT e he⟩)).trans ho
  have hCl (c : C) (e : E) :
      e∈actualRankClosure (r c) P ↔
      e∈actualRankClosure (loc (c,part c e)) (pick (c,part c e)) := by
    simp only [actualRankClosure,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hR,hR,direct_sum_insert_rank_eq_iff]
  have hClose (c : C) (b : B) :
      close (c,b)=(actualRankClosure (r c) P).filter (fun e => part c e=b) := by
    ext e
    simp only [close,dom,pick,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,hb⟩
      refine ⟨(hCl c e).mpr ?_,hb⟩
      simpa only [pick,hb] using h
    · rintro ⟨h,hb⟩
      exact ⟨by simpa only [pick,hb] using (hCl c e).mp h,hb⟩
  have hTotal : (∑ p : C×B,slack p)=
      ∑ c : C,((P.card:ℝ)-rankLoad x (actualRankClosure (r c) P)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    simp only [slack,Finset.sum_sub_distrib]
    have hRank : (∑ b : B,(loc (c,b) (P.filter (fun e => part c e=b)):ℝ))=P.card := by
      exact_mod_cast (hR c P).symm.trans (hP c)
    simp only [pick] at *
    rw [hRank]
    congr 1
    simp_rw [hClose]
    exact sparse_direct_volume_partition (part c) x _
  let O := (Finset.univ : Finset (C×B)).filter ord
  let OF := O.filter (fun p => (pick p).Nonempty)
  let V := sparseOrdinaryRows part ord P
  let toPart (i : E×C) := (i.2,part i.2 i.1)
  have hI : Set.InjOn toPart (↑V : Set (E×C)) := by
    rintro ⟨a,c⟩ ha ⟨b,d⟩ hb he
    have hc : c=d := congrArg Prod.fst he
    subst d
    have hp : part c a=part c b := congrArg Prod.snd he
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hEq := sparse_ordinary_rows_unique_per_color r hr part loc hR h0 ord hOrd P hP c a b
      (Finset.mem_product.mp ha'.1).1 (Finset.mem_product.mp hb'.1).1 a
      ((sparse_mem_ordinary_fiber part ord c a a).mpr ⟨ha'.2,rfl⟩)
      ((sparse_mem_ordinary_fiber part ord c a b).mpr ⟨hb'.2,hp⟩)
    exact Prod.ext hEq rfl
  have hOF : V.image toPart=OF := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨a,c⟩,ha,rfl⟩ := Finset.mem_image.mp hp
      have hh := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2⟩,
        ⟨a,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hh.1).1,rfl⟩⟩⟩
    · intro hp
      have hh := Finset.mem_filter.mp hp
      obtain ⟨a,ha⟩ := hh.2
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp ha
      have hOrd' := (Finset.mem_filter.mp hh.1).2
      exact Finset.mem_image.mpr ⟨(a,p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩,by simpa only [he] using hOrd'⟩,
        Prod.ext rfl he⟩
  have hLocal (p : C×B) (hp : p∈O) :
      slack p=if (pick p).Nonempty then 1-rankLoad x (dom p) else 0 := by
    have ho := (Finset.mem_filter.mp hp).2
    have hEq : pick p=P∩dom p := by ext a; simp [pick,dom]
    by_cases hE : (dom p).Nonempty
    · have hLoop (a : E) (ha : a∈dom p) : loc p {a}=1 := by
        have h := direct_sum_same_part_rank (part p.1) (fun b => loc (p.1,b)) (r p.1) (hR p.1)
          (fun b => h0 (p.1,b)) {a} p.2
          (fun e he => Finset.mem_singleton.mp he ▸ (Finset.mem_filter.mp ha).2)
        rw [hr.singleton] at h
        exact h.symm
      obtain ⟨a,ha⟩ := hE
      have hUp : loc p (dom p)≤1 := ho
      have hLo := hm p (Finset.singleton_subset_iff.mpr ha)
      rw [hLoop a ha] at hLo
      have hRank : loc p (dom p)=1 := le_antisymm hUp hLo
      unfold slack close
      rw [hEq]
      exact sparse_ordinary_hit_closure_slack (loc p) (dom p) P (hm p) (h0 p) hRank hLoop x
    · have hh := Finset.not_nonempty_iff_eq_empty.mp hE
      simp [slack,close,hEq,hh,h0,rankLoad]
  have hOrdTotal : (∑ p∈O,slack p)=sparseOrdinarySlack part ord P x := by
    calc
      _ = ∑ p∈O,if (pick p).Nonempty then 1-rankLoad x (dom p) else 0 :=
        Finset.sum_congr rfl hLocal
      _ = ∑ p∈OF,(1-rankLoad x (dom p)) := by unfold OF; rw [Finset.sum_filter (s := O)]
      _ = _ := by
        rw [← hOF,Finset.sum_image hI]
        unfold sparseOrdinarySlack
        apply Finset.sum_congr rfl
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        simp [sparseOrdinaryFiber,h,dom,toPart]
  have hPart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (C×B)))
    (p := fun i => 1<loc i (dom i)) (f := slack)
  have hO : (Finset.univ : Finset (C×B)).filter (fun i => ¬1<loc i (dom i))=O := by
    ext i
    simp [O,ord,sparseActualOrdinary,dom]
  rw [hO,hOrdTotal,hTotal] at hPart
  change (∑ p ∈ Finset.univ.filter (fun i => 1<loc i (dom i)),slack p)=_
  exact eq_sub_of_add_eq hPart

#print axioms sparse_literal_residual_closure_slack
end
end MatroidBounds
