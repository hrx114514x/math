import Suite.MatroidV22SparseContactFinite
import Suite.MatroidV22SparseOriginalPrescribedClip

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B G : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [DecidableEq G] [Nonempty C]

/-- Exact Sparse Lemma 2 with actual ranks from the manuscript. Starting
with candidates feasible under contraction by P, prescribe two sparse
labels over any J ⊆ P, under the original 4k/5 contact budget. -/
theorem sparse_literal_two_prescribed_insertion
    (R : C→Finset E→ℕ) (hr : FiniteRankAxioms R)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c S,R c S=∑ b : B,loc (c,b) (S.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0)
    (hm : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T)
    (hs : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T)
    (hc : ∀ p S,loc p S≤S.card)
    (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ S,(∀ e∈S,part c e=b) → loc (c,b) S≤1)
    (groups : Finset G) (A : G→Finset E) (hDis : Set.PairwiseDisjoint (↑groups : Set G) A)
    (P J L : Finset E) (hJ : J⊆P) (hTwo : L.card≤2)
    (hInd : ∀ c,R c (J∪L)=(J∪L).card)
    (z : E→ℝ) (hz : ∀ e,0≤z e ∧ z e≤1) (hzOrig : ∀ c S,rankLoad z S≤R c S)
    (hzP : ∀ c S,S⊆groups.biUnion A → rankLoad z S≤finiteContractRank (R c) P S)
    (k : ℝ) (hk : 10^10≤k) (hK : (Fintype.card C:ℝ)=k)
    (hExc : ∀ a∈L∪groups.biUnion A,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬ordinary p)).card:ℝ)≤k/1000)
    (hMass : ∀ g∈groups,k-8*(k/1000)≤rankLoad z (A g))
    (hNear : ∀ g∈groups,∀ a∈A g,k-9*(k/1000)≤
      rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g))
    (hBudget : ∀ g∈groups,(∑ a∈L,rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g))≤4*k/5) :
    ∃ T : Finset E,T⊆groups.biUnion A ∧ Disjoint T (J∪L) ∧
      (∀ c,R c (T∪(J∪L))=(T∪(J∪L)).card) ∧
      ∀ g∈groups,(T∩A g).card=1 := by
  classical
  let N := sparseOrdinaryNeighbors part ordinary
  let NG (a : E) := if a∈groups.biUnion A then
      ((groups.biUnion A)∩N a).filter (fun b => ¬∃ g∈groups,a∈A g ∧ b∈A g)
    else ∅
  have hSym (a b : E) : a∈NG b ↔ b∈NG a := by
    unfold NG
    by_cases ha : a∈groups.biUnion A <;> by_cases hb : b∈groups.biUnion A <;> simp [ha,hb]
    rw [sparse_ordinary_neighbors_symm part ordinary a b]
    tauto
  have hD (a : E) (ha : a∈groups.biUnion A) : rankLoad z (NG a)≤9*(k/1000) := by
    obtain ⟨g,hg,hag⟩ := Finset.mem_biUnion.mp ha
    have hCap := (sparse_ordinary_contact_cap part ordinary loc R hr hR h0 hOrd z
      (fun e => (hz e).1) hzOrig a).trans_eq hK
    apply sparse_insertion_cross_neighbor_bound (A g) (N a) (NG a) z k
      (fun e => (hz e).1) (hNear g hg a hag) hCap
    intro b hb
    have hh : b∈((groups.biUnion A)∩N a).filter (fun b => ¬∃ g∈groups,a∈A g ∧ b∈A g) := by
      unfold NG at hb; simpa only [if_pos ha] using hb
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hh).1).2,
      fun hbg => (Finset.mem_filter.mp hh).2 ⟨g,hg,hag,hbg⟩⟩
  have hContact (g : G) (hg : g∈groups) (j : G) (hj : j∈groups) (hn : g≠j)
      (a : E) (ha : a∈A g) (b : E) (hb : b∈A j)
      (c : C) (he : part c a=part c b) (ho : ordinary (c,part c a)) : a∈NG b := by
    have hbb : b∈groups.biUnion A := Finset.mem_biUnion.mpr ⟨j,hj,hb⟩
    simp only [NG,hbb,if_true,Finset.mem_filter,Finset.mem_inter]
    refine ⟨⟨Finset.mem_biUnion.mpr ⟨g,hg,ha⟩,(sparse_mem_ordinary_neighbors part ordinary a b).mpr
      (Or.inr ⟨c,he,by simpa [← he] using ho⟩)⟩,?_⟩
    rintro ⟨v,hv,hbv,hav⟩
    by_cases heq : g=v
    · subst v; exact (Finset.disjoint_left.mp (hDis hg hj hn)) hbv hb
    · exact (Finset.disjoint_left.mp (hDis hg hv heq)) ha hav
  let rem := L.biUnion N
  let remain := groups.biUnion A\rem
  let w (e : E) := if e∈remain then z e else 0
  have hw (e : E) : 0≤w e ∧ w e≤z e := by
    by_cases he : e∈remain <;> simp [w,he,(hz e).1]
  let R' (c : C) := finiteContractRank (R c) J
  let Jloc (p : C×B) := J.filter (fun e => part p.1 e=p.2)
  let loc' (p : C×B) := finiteContractRank (loc p) (Jloc p)
  obtain ⟨h0',hm',hs',hc',_⟩ :=
    sparse_contracted_component_rank_axioms loc hm hs hc Jloc ordinary part hOrd
  have hwFeas (c : C) (T : Finset E) : rankLoad w T≤R' c T := by
    have hZ := hzP c (T∩remain) (Finset.inter_subset_right.trans Finset.sdiff_subset)
    have hRank : finiteContractRank (R c) P (T∩remain)≤R' c T :=
      (finite_contract_rank_antitone (R c) (hr.mono c) (hr.submod c) J P hJ _).trans
       (Nat.sub_le_sub_right (hr.mono c
         (Finset.union_subset_union Finset.inter_subset_left Finset.Subset.rfl)) _)
    have heq : rankLoad w T=rankLoad z (T∩remain) := by
      unfold rankLoad
      rw [← Finset.filter_mem_eq_inter,Finset.sum_filter]
    rw [heq]
    exact hZ.trans (by exact_mod_cast hRank)
  have hZero (c : C) (b : B) (ho : ordinary (c,b)) (hHit : ∃ a∈L,part c a=b)
      (e : E) (he : part c e=b) : w e=0 := by
    obtain ⟨a,ha,hA⟩ := hHit
    have he' : e∈rem := Finset.mem_biUnion.mpr ⟨a,ha,(sparse_mem_ordinary_neighbors part ordinary e a).mpr
      (Or.inr ⟨c,he.trans hA.symm,by simpa [hA] using ho⟩)⟩
    have hN : e∉remain := fun h => (Finset.mem_sdiff.mp h).2 he'
    simp [w,hN]
  obtain ⟨y,hy,hyFeas,hyLoss⟩ := sparse_ordinary_deleted_exceptional_clip
    part loc' R' (sparse_contract_direct_sum_exact part loc R hR hm J) h0' hm' hs' hc'
    ordinary L w (fun e => (hw e).1) hwFeas hZero (k/1000) (by positivity) hTwo
    (fun a ha => hExc a (Finset.mem_union_left _ ha))
  have hyRank (c : C) (T : Finset E) : rankLoad y T≤finiteContractRank (R c) (J∪L) T := by
    have hh := hyFeas c T
    unfold R' at hh
    rw [sparse_nested_contraction_rank (R c) (fun _ _ h => hr.mono c h)] at hh
    exact hh
  have hRemoved (g : G) (hg : g∈groups) : rankLoad z (A g∩rem)≤4*k/5 := by
    have he : A g∩rem=L.biUnion (fun a => N a∩A g) := by
      ext b
      simp only [rem,Finset.mem_inter,Finset.mem_biUnion]
      constructor
      · rintro ⟨hb,a,ha,hb'⟩
        exact ⟨a,ha,hb',hb⟩
      · rintro ⟨a,ha,hb',hb⟩
        exact ⟨hb,a,ha,hb'⟩
    rw [he]
    exact (sparse_load_biUnion_le L (fun a => N a∩A g) z (fun e => (hz e).1)).trans (hBudget g hg)
  have hRemain (g : G) (hg : g∈groups) :
      rankLoad w (A g)=rankLoad z (A g\rem) := by
    have he : A g∩remain=A g\rem := by
      have hAJ := Finset.subset_biUnion_of_mem A hg
      ext e
      simp only [remain,Finset.mem_inter,Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hAJ h.1,h.2⟩⟩
    unfold rankLoad
    rw [← he,← Finset.filter_mem_eq_inter,Finset.sum_filter]
  have hYMass (g : G) (hg : g∈groups) : 2*(1+9*(k/1000)+k/1000)≤rankLoad y (A g) := by
    have hPart : rankLoad z (A g\rem)+rankLoad z (A g∩rem)=rankLoad z (A g) := by
      unfold rankLoad
      have h := Finset.sum_sdiff (f := z) (show A g∩rem⊆A g from Finset.inter_subset_left)
      simpa [Finset.sdiff_inter_self_right] using h
    have hLoss := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (A g))
      (fun e _ _ => sub_nonneg.mpr (hy e).2)).trans hyLoss
    rw [Finset.sum_sub_distrib] at hLoss
    change rankLoad w (A g)-rankLoad y (A g)≤2*(k/1000) at hLoss
    rw [hRemain g hg] at hLoss
    linarith only [hPart,hLoss,hRemoved g hg,hMass g hg,hk]
  exact private_complete_prescribed_from_caps groups A hDis part loc R hR hm hs hc
    ordinary hOrd NG hSym hContact (J∪L) hInd y (fun e => ⟨(hy e).1,
      (hy e).2.trans ((hw e).2.trans (hz e).2)⟩) hyRank
    (9*(k/1000)) (k/1000) (by positivity) (by positivity)
    (fun e he => (Finset.sum_le_sum (fun a _ => (hy a).2.trans (hw a).2)).trans (hD e he))
    (fun e he => hExc e (Finset.mem_union_right _ he)) hYMass

#print axioms sparse_literal_two_prescribed_insertion
end
end MatroidBounds
