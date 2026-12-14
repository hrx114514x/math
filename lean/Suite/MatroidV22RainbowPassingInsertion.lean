import Suite.MatroidV22RainbowActualInsertion
import Suite.MatroidV22RainbowActualDegree

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparseRainbowPass (r : C→Finset E→ℕ) (part : C→E→B) (S : Finset E)
    (anchor : E→C) (e a : E) : Prop :=
  ∀ c, if c=anchor a then part c a≠part c e else
    a∉actualRankClosure (r c) (insert e S)

/-- Prescribe the new label and an optional further label. Given the
literal passing groups and the one optional ordinary-neighbor charge,
complete all of them in the original matroids. -/
theorem sparse_rainbow_insert_passed_families
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p T,loc p T≤T.card)
    (S P G : Finset E) (hS : commonRankIndependent r S) (hP : P⊆S) (hG : G⊆S\P)
    (A : E→Finset E) (hDis : Set.PairwiseDisjoint (↑G : Set E) A)
    (anchor : E→C)
    (hFam : ∀ g∈G,∀ a∈A g,a∉S ∧
      sparseActualOrdinary part loc (anchor a,part (anchor a) g) ∧
      part (anchor a) a=part (anchor a) g ∧
      (∀ c,c≠anchor a → a∉actualRankClosure (r c) S))
    (w : E→ℝ) (hw : ∀ e,0≤w e ∧ w e≤1)
    (hFeas : ∀ c T,(∀ a∈T,a∉actualRankClosure (r c) S) → rankLoad w T≤finiteContractRank (r c) S T)
    (k H : ℝ) (hk : 1000≤k) (hH : 0≤H) (hHk : H≤k/100)
    (hExc : ∀ e,((Finset.univ.filter (fun p : C×B => part p.1 e=p.2 ∧
      ¬sparseActualOrdinary part loc p)).card:ℝ)≤H)
    (hDegree : ∀ g∈G,∀ a∈A g,rankLoad w
      (sparseOrdinaryNeighbors part (sparseActualOrdinary part loc) a\A g)≤5*H+1)
    (e : E) (U : Finset E) (hU : U.card≤1) (hJ : commonRankIndependent r (P∪insert e U))
    (hPass : ∀ g∈G,k/4≤rankLoad w ((A g).filter (sparseRainbowPass r part S anchor e)))
    (hCut : ∀ g∈G,rankLoad w (((A g).filter (sparseRainbowPass r part S anchor e))∩
      U.biUnion (sparseOrdinaryNeighbors part (sparseActualOrdinary part loc)))≤5*H+1) :
    ∃ T : Finset E,T⊆G.biUnion A ∧ Disjoint T (P∪insert e U) ∧
      commonRankIndependent r (T∪(P∪insert e U)) ∧ ∀ g∈G,(T∩A g).card=1 := by
  classical
  let ord := sparseActualOrdinary part loc
  let N := sparseOrdinaryNeighbors part ord
  let D := U.biUnion N
  let F (g : E) := (A g).filter (sparseRainbowPass r part S anchor e)\D
  let J := P∪insert e U
  have hOrd (c : C) (b : B) (h : ord (c,b)) (T : Finset E) (hT : ∀ a∈T,part c a=b) :
      loc (c,b) T≤1 := (hm (c,b) (show T⊆Finset.univ.filter (fun e => part c e=b) from
        fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT a ha⟩)).trans h
  have hFS (g : E) : F g⊆A g := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hPassF (g : E) (a : E) (ha : a∈F g) :
      sparseRainbowPass r part S anchor e a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
  have hFDis : Set.PairwiseDisjoint (↑G : Set E) F := fun g hg j hj hn =>
    (hDis hg hj hn).mono (hFS _) (hFS _)
  have hFU : G.biUnion F⊆G.biUnion A := Finset.biUnion_subset.mpr
    (fun g hg => (hFS g).trans (Finset.subset_biUnion_of_mem _ hg))
  have hMass (g : E) (hg : g∈G) : k/4-(5*H+1)≤rankLoad w (F g) := by
    let T := (A g).filter (sparseRainbowPass r part S anchor e)
    have h := Finset.sum_sdiff (f := w) (show T∩D⊆T from Finset.inter_subset_left)
    have he : T\(T∩D)=F g := by
      ext a
      simp only [F,T,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [he] at h
    change rankLoad w (F g)+rankLoad w (T∩D)=rankLoad w T at h
    have hc : rankLoad w (T∩D)≤5*H+1 := hCut g hg
    have hp : k/4≤rankLoad w T := hPass g hg
    linarith only [h,hc,hp]
  have hNo (a : E) (ha : a∈G.biUnion F) (b : E) (hb : b∈J) (c : C)
      (ho : ord (c,part c a)) : part c a≠part c b := by
    intro he
    obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp ha
    have hf := hFam g hg a (hFS g ha')
    have hOrdB : ord (c,part c b) := he ▸ ho
    have hOrdMem : a∈sparseOrdinaryFiber part ord c b :=
      (sparse_mem_ordinary_fiber part ord c a b).mpr ⟨hOrdB,he⟩
    rcases Finset.mem_union.mp hb with hbp|hb'
    · have hh := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ord hOrd S c b (hP hbp) a hOrdMem
      have hc₀ : c=anchor a := by
        apply Classical.byContradiction
        intro hn
        exact hf.2.2.2 c hn (Finset.mem_filter.mp hh).2
      subst c
      have hg' : g∈S\P := hG hg
      have hEq := sparse_ordinary_rows_unique_per_color r hr part loc hR h0 ord hOrd S hS
        (anchor a) b g (hP hbp) (Finset.mem_sdiff.mp hg').1 a hOrdMem
        ((sparse_mem_ordinary_fiber part ord _ _ _).mpr ⟨hf.2.1,hf.2.2.1⟩)
      exact (Finset.mem_sdiff.mp hg').2 (hEq ▸ hbp)
    · rcases Finset.mem_insert.mp hb' with rfl|hbU
      · have hp := hPassF g a ha' c
        by_cases hc₀ : c=anchor a
        · exact (by simpa only [if_pos hc₀] using hp : part c a≠part c b) he
        · have hh := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ord hOrd (insert b S)
            c b (Finset.mem_insert_self _ _) a hOrdMem
          exact (by simpa only [if_neg hc₀] using hp : a∉actualRankClosure (r c) (insert b S))
            (Finset.mem_filter.mp hh).2
      · exact (Finset.mem_sdiff.mp ha').2 (Finset.mem_biUnion.mpr ⟨b,hbU,
          (sparse_mem_ordinary_neighbors part ord a b).mpr (Or.inr ⟨c,he,hOrdB⟩)⟩)
  have hAway : Disjoint (G.biUnion F) J := by
    apply Finset.disjoint_left.mpr
    intro a ha hJ'
    obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp ha
    have h := hFam g hg a (hFS g ha')
    have ho : ord (anchor a,part (anchor a) a) := h.2.2.1.symm ▸ h.2.1
    exact hNo a ha a hJ' (anchor a) ho rfl
  let NG (a : E) := if a∈G.biUnion F then
      ((G.biUnion F)∩N a).filter (fun b => ¬∃ g∈G,a∈A g ∧ b∈A g)
    else ∅
  have hSym (a b : E) : a∈NG b ↔ b∈NG a := by
    unfold NG
    by_cases ha : a∈G.biUnion F <;> by_cases hb : b∈G.biUnion F <;> simp [ha,hb]
    rw [sparse_ordinary_neighbors_symm part ord a b]
    tauto
  have hD (a : E) : rankLoad w (NG a)≤5*H+1 := by
    by_cases ha : a∈G.biUnion F
    · obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp ha
      have hSub : NG a⊆N a\A g := by
        intro b hb
        have hh := Finset.mem_filter.mp (show b∈((G.biUnion F)∩N a).filter
          (fun b => ¬∃ g∈G,a∈A g ∧ b∈A g) by simpa only [NG,if_pos ha] using hb)
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hh.1).2,fun h => hh.2 ⟨g,hg,hFS g ha',h⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => (hw e).1)).trans
        (hDegree g hg a (hFS g ha'))
    · rw [show NG a=∅ by exact if_neg ha]
      change (0:ℝ)≤5*H+1
      linarith only [hH]
  have hContact (g : E) (hg : g∈G) (j : E) (hj : j∈G) (hn : g≠j)
      (a : E) (ha : a∈F g) (b : E) (hb : b∈F j) (c : C)
      (he : part c a=part c b) (ho : ord (c,part c a)) : a∈NG b := by
    have hB : b∈G.biUnion F := Finset.mem_biUnion.mpr ⟨j,hj,hb⟩
    simp only [NG,if_pos hB,Finset.mem_filter,Finset.mem_inter]
    refine ⟨⟨Finset.mem_biUnion.mpr ⟨g,hg,ha⟩,
      (sparse_mem_ordinary_neighbors part ord a b).mpr (Or.inr ⟨c,he,he ▸ ho⟩)⟩,?_⟩
    rintro ⟨v,hv,hbv,hav⟩
    by_cases h : g=v
    · subst v; exact (Finset.disjoint_left.mp (hDis hg hj hn)) hbv (hFS j hb)
    · exact (Finset.disjoint_left.mp (hDis hg hv h)) (hFS g ha) hav
  have hL : (insert e U).card≤2 := (Finset.card_insert_le e U).trans (by omega)
  obtain ⟨T,hT,hTD,hTI,hCount⟩ := sparse_rainbow_actual_one_percent_insertion r hr part loc
    hR h0 hm hs hc S P (insert e U) hP hL hJ G F hFDis w hw hFeas
    (fun a ha c ho => by
      obtain ⟨g,hg,ha'⟩ := Finset.mem_biUnion.mp ha
      have h := hFam g hg a (hFS g ha')
      exact h.2.2.2 c (fun he => ho ((he ▸ h.2.2.1).symm ▸ (he ▸ h.2.1))))
    hAway hNo NG hSym hContact k H hk hH hHk hD hExc hMass
  refine ⟨T,hT.trans hFU,hTD,hTI,?_⟩
  intro g hg
  have hEq : T∩A g=T∩F g := by
    ext a
    constructor
    · intro ha
      obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp (hT (Finset.mem_inter.mp ha).1)
      have he : g=j := by
        apply Classical.byContradiction
        intro hn
        exact Finset.disjoint_left.mp (hDis hg hj hn) (Finset.mem_inter.mp ha).2 (hFS j haj)
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,he.symm ▸ haj⟩
    · intro ha
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,hFS g (Finset.mem_inter.mp ha).2⟩
  exact hEq ▸ hCount g hg

#print axioms sparse_rainbow_insert_passed_families
end
end MatroidBounds
