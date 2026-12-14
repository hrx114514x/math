import Suite.MatroidV22SparseIncidenceCounting

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparseBlockedColors (r : C→Finset E→ℕ) (P : Finset E) (e : E) : Finset C :=
  Finset.univ.filter (fun c => e∈actualRankClosure (r c) P)

def sparseOrdinaryRows (part : C→E→B) (ordinary : C×B→Prop) (P : Finset E) : Finset (E×C) :=
  (P.product Finset.univ).filter (fun i => ordinary (i.2,part i.2 i.1))

theorem sparse_mem_ordinary_fiber
    (part : C→E→B) (ordinary : C×B→Prop) (c : C) (a f : E) :
    a∈sparseOrdinaryFiber part ordinary c f ↔ ordinary (c,part c f) ∧ part c a=part c f := by
  by_cases h : ordinary (c,part c f) <;> simp [sparseOrdinaryFiber,h]

theorem sparse_ordinary_rows_unique_per_color
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P : Finset E) (hP : ∀ c,r c P=P.card)
    (c : C) (f g : E) (hf : f∈P) (hg : g∈P)
    (a : E) (hF : a∈sparseOrdinaryFiber part ordinary c f)
    (hG : a∈sparseOrdinaryFiber part ordinary c g) : f=g := by
  classical
  apply Classical.byContradiction
  intro hne
  have hF' := (sparse_mem_ordinary_fiber part ordinary c a f).mp hF
  have hG' := (sparse_mem_ordinary_fiber part ordinary c a g).mp hG
  have hPart : ∀ e∈({f,g}:Finset E),part c e=part c f := by
    intro e he
    rcases Finset.mem_insert.mp he with he|he
    · rw [he]
    · rw [Finset.mem_singleton.mp he,← hG'.2,hF'.2]
  have hRank := direct_sum_same_part_rank (part c) (fun b => loc (c,b))
    (r c) (hR c) (fun b => h0 (c,b)) {f,g} (part c f) hPart
  have hOne := hOrd c (part c f) hF'.1 {f,g} hPart
  have hSub := independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) P {f,g}
    (Finset.insert_subset hf (Finset.singleton_subset_iff.mpr hg)) (hP c)
  have hCard : ({f,g}:Finset E).card=2 := by simp [hne]
  rw [hRank,hCard] at hSub
  exact (by omega : ¬(2:ℕ)≤1) (hSub ▸ hOne)

theorem sparse_ordinary_hit_is_blocked
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P : Finset E) (c : C) (f : E) (hf : f∈P) (a : E)
    (ha : a∈sparseOrdinaryFiber part ordinary c f) : c∈sparseBlockedColors r P a := by
  have hp := (sparse_mem_ordinary_fiber part ordinary c a f).mp ha
  have hPart : ∀ e∈({a,f}:Finset E),part c e=part c f := by
    intro e he
    rcases Finset.mem_insert.mp he with he|he
    · rw [he,hp.2]
    · rw [Finset.mem_singleton.mp he]
  have hPar := (direct_sum_same_part_rank (part c) (fun b => loc (c,b)) (r c)
    (hR c) (fun b => h0 (c,b)) {a,f} (part c f) hPart).trans_le
    (hOrd c _ hp.1 _ hPart)
  have hEq := parallel_insert_rank_eq (r c) (hr.mono c) (hr.submod c) a f
    (hr.singleton c a) (hr.singleton c f) hPar P
  rw [Finset.insert_eq_of_mem hf] at hEq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEq⟩⟩

theorem sparse_unique_ordinary_blocker_client
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (part : C→E→B) (loc : C×B→Finset E→ℕ)
    (hR : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b)))
    (h0 : ∀ p,loc p ∅=0) (ordinary : C×B→Prop)
    (hOrd : ∀ c b,ordinary (c,b) → ∀ T,(∀ e∈T,part c e=b) → loc (c,b) T≤1)
    (P : Finset E) (c : C) (f : E) (hf : f∈P) (a : E)
    (ha : a∈sparseOrdinaryFiber part ordinary c f) (hD : (sparseBlockedColors r P a).card=1) :
    ∃ i,part i a=part i f ∧ ordinary (i,part i a) ∧
      ∀ j,j≠i → finiteContractRank (r j) P {a}=1 := by
  have hB := sparse_ordinary_hit_is_blocked r hr part loc hR h0 ordinary hOrd P c f hf a ha
  have hC := (sparse_mem_ordinary_fiber part ordinary c a f).mp ha
  refine ⟨c,hC.2,by simpa [hC.2] using hC.1,?_⟩
  intro j hj
  apply (sparse_contract_singleton_free_iff r hr j P a).mpr
  intro h
  have hJ : j∈sparseBlockedColors r P a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  exact hj ((Finset.card_le_one_iff.mp hD.le) hJ hB)

#print axioms sparse_ordinary_rows_unique_per_color
#print axioms sparse_ordinary_hit_is_blocked
#print axioms sparse_unique_ordinary_blocker_client
end
end MatroidBounds
