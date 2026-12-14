import Suite.MatroidV22SparseLiteralSlackIdentity
import Suite.MatroidV10SparseMergeClips

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- The literal single-blocker, equal-price clients used by the
early sparse and rainbow manuscripts. -/
def sparseRainbowAnchorRow
    (r : C→Finset E→ℕ) (part : C→E→B) (ordinary : C×B→Prop)
    (S : Finset E) (q : E→ℝ) (f : E) (c : C) : Finset E :=
  (sparseOrdinaryFiber part ordinary c f).filter
    (fun a => a∉S ∧ q a=q f ∧ (sparseBlockedColors r S a).card=1)

def sparseRainbowClosureSlack (r : C→Finset E→ℕ) (S : Finset E) (x : E→ℝ) : ℝ :=
  ∑ c : C,((S.card:ℝ)-rankLoad x (actualRankClosure (r c) S))

/-- Build the actual anchored families and the common residual weights
using true ranks. No assumed representative law or precomputed
deficiency data enters this construction. -/
theorem sparse_rainbow_actual_anchor_families
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (S : Finset E) (hS : commonRankIndependent r S)
    (x q : E→ℝ) (hx : x∈commonRankSet r) :
    let ord := sparseActualOrdinary part loc
    let Row := sparseRainbowAnchorRow r part ord S q
    ∃ (A : E→Finset E) (anchor : E→C) (w : E→ℝ),
      (∀ f∈S,∀ c,(A f).filter (fun a => anchor a=c)=Row f c) ∧
      Set.PairwiseDisjoint (↑S : Set E) A ∧
      (∀ f∈S,∀ a∈A f,a∉S ∧ q a=q f ∧ ord (anchor a,part (anchor a) f) ∧
        part (anchor a) a=part (anchor a) f ∧
        a∈actualRankClosure (r (anchor a)) S ∧
        ∀ c,c≠anchor a → a∉actualRankClosure (r c) S) ∧
      (∀ e,0≤w e ∧ w e≤x e) ∧
      (∀ c T,(∀ e∈T,e∉actualRankClosure (r c) S) →
        rankLoad w T≤finiteContractRank (r c) S T) ∧
      rankLoad x Finset.univ-rankLoad w Finset.univ≤sparseRainbowClosureSlack r S x := by
  classical
  dsimp only
  let ord := sparseActualOrdinary part loc
  let Row := sparseRainbowAnchorRow r part ord S q
  let Block (a : E) := sparseBlockedColors r S a
  let A (f : E) := (Finset.univ : Finset C).biUnion (Row f)
  let anchor (a : E) : C := if h : (Block a).Nonempty then h.choose else Classical.choice inferInstance
  have hOrd (c : C) (b : B) (h : ord (c,b)) (T : Finset E) (hT : ∀ a∈T,part c a=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun e => part c e=b) from
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans h
  have hRow (f : E) (hf : f∈S) (c : C) (a : E) (ha : a∈Row f c) :
      Block a={c} ∧ anchor a=c := by
    have hh := Finset.mem_filter.mp ha
    have hc := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ord hOrd S c f hf a hh.1
    have hCard : (Block a).card=1 := hh.2.2.2
    have hEq : Block a={c} := by
      ext j
      exact ⟨fun hj => Finset.mem_singleton.mpr (Finset.card_le_one.mp hCard.le _ hj _ hc),
        fun hj => Finset.mem_singleton.mp hj ▸ hc⟩
    have hn : (Block a).Nonempty := ⟨c,hc⟩
    refine ⟨hEq,?_⟩
    have hh : hn.choose∈Block a := hn.choose_spec
    have hh' : hn.choose∈({c}:Finset C) := Eq.mp (congrArg (fun T : Finset C => hn.choose∈T) hEq) hh
    simpa only [anchor,dif_pos hn] using Finset.mem_singleton.mp hh'
  have hEq (f : E) (hf : f∈S) (c : C) : (A f).filter (fun e => anchor e=c)=Row f c := by
    ext a
    constructor
    · intro h
      obtain ⟨j,hj,ha⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
      have hh := (hRow f hf j a ha).2.symm.trans (Finset.mem_filter.mp h).2
      exact hh ▸ ha
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,h⟩,(hRow f hf c a h).2⟩
  have hDis : Set.PairwiseDisjoint (↑S : Set E) A := by
    intro f hf f' hf' hne
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨c,hc,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j,hj,ha'⟩ := Finset.mem_biUnion.mp ha'
    have h := (hRow f hf c a ha).2.symm.trans (hRow f' hf' j a ha').2
    subst j
    exact hne (sparse_ordinary_rows_unique_per_color r hr part loc hR h0 ord hOrd S hS
      c f f' hf hf' a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha').1)
  have hSpec (f : E) (hf : f∈S) (a : E) (ha : a∈A f) :
      a∉S ∧ q a=q f ∧ ord (anchor a,part (anchor a) f) ∧
        part (anchor a) a=part (anchor a) f ∧ a∈actualRankClosure (r (anchor a)) S ∧
        ∀ c,c≠anchor a→a∉actualRankClosure (r c) S := by
    obtain ⟨c,_,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hB,hc⟩ := hRow f hf c a ha
    obtain ⟨hM,hnot,hq,hcard⟩ := Finset.mem_filter.mp ha
    have hO : ord (c,part c f) := by
      apply Classical.byContradiction
      intro hno
      simp [sparseOrdinaryFiber,hno] at hM
    have hP : part c a=part c f := by
      rw [sparseOrdinaryFiber,if_pos hO] at hM
      exact (Finset.mem_filter.mp hM).2
    rw [hc]
    refine ⟨hnot,hq,hO,hP,?_,?_⟩
    · exact (Finset.mem_filter.mp (show c∈Block a by rw [hB]; exact Finset.mem_singleton_self _)).2
    · intro j hj he
      have hh : j∈Block a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      rw [hB] at hh
      exact hj (Finset.mem_singleton.mp hh)
  let Cl (c : C) := actualRankClosure (r c) S
  obtain ⟨w,hw,_,hFeas,hLoss⟩ := sparse_residual_simultaneous_clip
    (Finset.univ : Finset C) r Cl (fun c _ _ h => hr.mono c h) (hr.submod) x hx.1 hx.2
  refine ⟨A,anchor,w,hEq,hDis,hSpec,hw,?_,?_⟩
  · intro c T hT
    have hh := hFeas c (Finset.mem_univ _) T (Finset.disjoint_left.mpr hT)
    have hrC : r c (Cl c)=r c S := actualRankClosure_rank (r c) (hr.mono c) (hr.submod c) _
    have hE := rank_union_closure_eq (r c) (hr.mono c) (hr.submod c) S (Cl c) T
      (subset_actualRankClosure (r c) S) hrC
    unfold finiteContractRank at hh ⊢
    rw [Finset.union_comm T (Cl c),hE,Finset.union_comm S T,hrC] at hh
    exact hh
  · apply hLoss.trans_eq
    unfold sparseRainbowClosureSlack
    apply Finset.sum_congr rfl
    intro c _
    rw [actualRankClosure_rank (r c) (hr.mono c) (hr.submod c),hS c]

#print axioms sparse_rainbow_actual_anchor_families
end
end MatroidBounds
