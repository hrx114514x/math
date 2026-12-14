import Suite.MatroidV22SparseRepresentativeGeneral
import Suite.MatroidV10ClientClassification

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G]

/-- Bridge between the real rank-by-summand model and the generic
representative theorem. It prunes zero residual coefficients, uses
graph conflicts only for ordinary rank-one summands, charges exceptional
incidences on candidates alone, and returns literal rank independence. -/
theorem private_residual_group_representatives
    (groups : Finset G) (A : G→Finset E)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (R : C→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → loc (c,b) S≤1)
    (N : E→Finset E) (hSym : ∀ a b,a∈N b ↔ b∈N a)
    (hContact : ∀ g∈groups,∀ h∈groups,g≠h → ∀ a∈A g,∀ b∈A h,
      ∀ c,part c a=part c b → ordinary (c,part c a) → a∈N b)
    (x : E→ℝ) (hx : ∀ e,0≤x e ∧ x e≤1) (hFeas : ∀ c S,rankLoad x S≤R c S)
    (D k₀ : ℝ) (hD0 : 0≤D) (hk₀ : 0≤k₀)
    (hD : ∀ e∈groups.biUnion A,rankLoad x (N e)≤D)
    (hExc : ∀ e∈groups.biUnion A,((Finset.univ.filter (fun p : C×B =>
        part p.1 e=p.2 ∧ ¬ordinary p)).card:ℝ)≤k₀)
    (hMass : ∀ g∈groups,2*(1+D+k₀)≤rankLoad x (A g)) :
    ∃ S : Finset E,S⊆groups.biUnion A ∧ (∀ c,R c S=S.card) ∧
      ∀ g∈groups,(S∩A g).card=1 := by
  classical
  let B' (g : G) := (A g).filter (fun e => 0<x e)
  let U := groups.biUnion B'
  have hBU : U⊆groups.biUnion A := Finset.biUnion_subset.mpr (fun g hg =>
    (Finset.filter_subset _ _).trans (Finset.subset_biUnion_of_mem _ hg))
  have hDis' : Set.PairwiseDisjoint (↑groups : Set G) B' :=
    fun i hi j hj hne => Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hDis hi hj hne))
  let N' (e : E) := if e∈U then (N e).filter (fun b => b∈U) else ∅
  let dom (p : C×B) := U.filter (fun e => part p.1 e=p.2 ∧ ¬ordinary p)
  have hD' (e : E) : rankLoad x (N' e)≤D := by
    by_cases he : e∈U
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (by simp [N',he]) (fun e _ _ => (hx e).1)).trans
        (hD e (hBU he))
    · simpa [N',he,rankLoad] using hD0
  have hSym' (a b : E) : a∈N' b ↔ b∈N' a := by
    by_cases ha : a∈U <;> by_cases hb : b∈U <;> simp [N',ha,hb,hSym]
  have hInc (e : E) : ((Finset.univ.filter (fun p => e∈dom p)).card:ℝ)≤k₀ := by
    by_cases he : e∈U
    · simpa [dom,he] using hExc e (hBU he)
    · simpa [dom,he] using hk₀
  have hMass' (g : G) (hg : g∈groups) : 2*(1+D+k₀)≤rankLoad x (B' g) := by
    have he : rankLoad x (B' g)=rankLoad x (A g) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e he hN
      apply le_antisymm _ (hx e).1
      exact le_of_not_gt (fun h => hN (Finset.mem_filter.mpr ⟨he,h⟩))
    rw [he]
    exact hMass g hg
  have hLoc (c : C) (b : B) (S : Finset E) (hS : ∀ e∈S,part c e=b) :
      R c S=loc (c,b) S := direct_sum_same_part_rank (part c) (fun b => loc (c,b))
      (R c) (hR c) (fun b => h0 (c,b)) S b hS
  have hFeas' (p : C×B) (S : Finset E) (hS : S⊆dom p) : rankLoad x S≤loc p S := by
    have he := hLoc p.1 p.2 S (fun e he => (Finset.mem_filter.mp (hS he)).2.1)
    exact he ▸ hFeas p.1 S
  obtain ⟨S,hS,hG,hRank,hCount⟩ :=
    sparse_weighted_representatives_general groups B' hDis' N' hSym' dom loc hm hs hc
      x hx hFeas' D k₀ hD0 hk₀ hD' hInc hMass'
  have hOldCount (g : G) (hg : g∈groups) : (S∩A g).card=1 := by
    have he : S∩A g=S∩B' g := by
      ext e
      constructor
      · intro h
        obtain ⟨he,ha⟩ := Finset.mem_inter.mp h
        obtain ⟨j,hj,hPos⟩ := Finset.mem_biUnion.mp (hS he)
        exact Finset.mem_inter.mpr ⟨he,Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp hPos).2⟩⟩
      · intro h
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1⟩
    rw [he]
    exact hCount g hg
  refine ⟨S,hS.trans hBU,?_,hOldCount⟩
  intro c
  rw [hR c,← show (∑ b : B,(S.filter (fun e => part c e=b)).card)=S.card by
    simpa using Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset B) (part c)]
  apply Finset.sum_congr rfl
  intro b _
  let T := S.filter (fun e => part c e=b)
  change loc (c,b) T=T.card
  by_cases ho : ordinary (c,b)
  · have hSmall : T.card≤1 := by
      apply Finset.card_le_one.mpr
      intro e he f hf
      by_contra hne
      have heS := (Finset.mem_filter.mp he).1
      have hfS := (Finset.mem_filter.mp hf).1
      obtain ⟨i,hi,heI⟩ := Finset.mem_biUnion.mp (hS heS)
      obtain ⟨j,hj,hfJ⟩ := Finset.mem_biUnion.mp (hS hfS)
      have hIJ : i≠j := by
        intro heq
        subst j
        have hh : (S∩A i).card≤1 := by rw [hOldCount i hi]
        exact hne (Finset.card_le_one.mp hh e
          (Finset.mem_inter.mpr ⟨heS,(Finset.mem_filter.mp heI).1⟩)
          f (Finset.mem_inter.mpr ⟨hfS,(Finset.mem_filter.mp hfJ).1⟩))
      have hb : part c e=b := (Finset.mem_filter.mp he).2
      have hN := hContact i hi j hj hIJ e (Finset.mem_filter.mp heI).1 f
        (Finset.mem_filter.mp hfJ).1 c (hb.trans (Finset.mem_filter.mp hf).2.symm) (by simpa [hb] using ho)
      have heU : e∈U := hS heS
      have hfU : f∈U := hS hfS
      exact hG e heS f hfS hne (by simp [N',heU,hfU,hN])
    by_cases hEmpty : T=∅
    · simp [hEmpty,h0]
    · obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hT : T={e} := by
        ext f
        simp only [Finset.mem_singleton]
        exact ⟨fun h => Finset.card_le_one.mp hSmall f h e he,fun h => h.symm ▸ he⟩
      have heU := hS (Finset.mem_filter.mp he).1
      obtain ⟨g,hg,hef⟩ := Finset.mem_biUnion.mp heU
      have hPos := (Finset.mem_filter.mp hef).2
      have heR : x e≤loc (c,b) {e} := by
        have hh := hLoc c b {e} (fun a ha => (Finset.mem_singleton.mp ha).symm ▸ (Finset.mem_filter.mp he).2)
        simpa [rankLoad,hh] using hFeas c {e}
      have heC : loc (c,b) {e}≤1 := by simpa using hc (c,b) ({e}:Finset E)
      have h1 : 0<loc (c,b) {e} := by exact_mod_cast hPos.trans_le heR
      rw [hT,Finset.card_singleton]
      omega
  · have hEq : T=S∩dom (c,b) := by
      ext e
      simp only [T,dom,Finset.mem_filter,Finset.mem_inter,ho,not_false_eq_true,and_true]
      exact ⟨fun h => ⟨h.1,hS h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [hEq]
    exact hRank (c,b)

#print axioms private_residual_group_representatives
end
end MatroidBounds
