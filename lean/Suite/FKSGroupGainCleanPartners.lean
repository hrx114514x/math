import Suite.FKSGroupCapacityScore
import Suite.FKSExchange

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainCleanPartners (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ : ℝ)
    (s : Finset E) (f : E) : Finset E := open Classical in
  H.filter (fun e =>
    blockers ed (s∩H) e={f} ∧
    capacityPrice h (blockers ed (s\H) e)≤δ ∧
    h f-2*δ≤h e)

theorem gainCleanPartners_subset (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ : ℝ)
    (s : Finset E) (f : E) : gainCleanPartners ed h H δ s f⊆H :=
  Finset.filter_subset _ _

theorem gainCleanPartners_disjoint (ed : E→Finset V) (h : E→ℝ) (H : Finset E) (δ : ℝ)
    (s : Finset E) (f g : E) (hfg : f≠g) :
    Disjoint (gainCleanPartners ed h H δ s f) (gainCleanPartners ed h H δ s g) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact hfg (Finset.singleton_inj.mp ((Finset.mem_filter.mp he).2.1.symm.trans (Finset.mem_filter.mp hf).2.1))

theorem near_optimum_exchange_bound (ed : E→Finset V) (h : E→ℝ)
    (s i : Finset E) (ε : ℝ) (hne : ∀ e,(ed e).Nonempty)
    (hs : Matching ed s)
    (hOpt : ∀ t,Matching ed t→capacityPrice h t≤capacityPrice h s+ε)
    (hi : Matching ed i) :
    capacityPrice h i≤capacityPrice h (i.biUnion (blockers ed s))+ε := by
  let u := i.biUnion (blockers ed s)
  have hu : u⊆s := by
    intro f hf
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_filter.mp he).1
  have hD : Disjoint (s\u) i := by
    apply Finset.disjoint_left.mpr
    intro e he hi
    obtain ⟨v,hv⟩ := hne e
    exact (Finset.mem_sdiff.mp he).2
      (Finset.mem_biUnion.mpr ⟨e,hi,Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp he).1,fun H => (Finset.disjoint_left.mp H) hv hv⟩⟩)
  have HB := hOpt ((s\u)∪i) (matching_exchange ed s i hs hi)
  unfold capacityPrice at HB ⊢
  change (∑ e∈(s\u)∪i,h e)≤_ at HB
  rw [Finset.sum_union hD,← Finset.sum_sdiff hu] at HB
  linarith only [HB]

/-- The actual clean possible exchange partners of a high pivot form
a clique in a sufficiently near-optimal matching. The margins are
exactly the two δ low charges and the two 2δ price errors. -/
theorem gain_clean_partners_clique (ed : E→Finset V) (h : E→ℝ) (H : Finset E)
    (δ ε : ℝ) (s : Finset E) (f : E)
    (hne : ∀ e,(ed e).Nonempty) (h0 : ∀ e,0≤h e) (hs : Matching ed s)
    (hOpt : ∀ t,Matching ed t→capacityPrice h t≤capacityPrice h s+ε)
    (hf : ε+6*δ<h f)
    (a c : E) (ha : a∈gainCleanPartners ed h H δ s f)
    (hc : c∈gainCleanPartners ed h H δ s f) (hac : a≠c) :
    ¬Disjoint (ed a) (ed c) := by
  classical
  intro hD
  let i : Finset E := {a,c}
  have hm : Matching ed i := by
    intro e he f' hf hne
    simp only [i,Finset.mem_insert,Finset.mem_singleton] at he hf
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> first | exact hD | exact hD.symm | exact (hne rfl).elim
  obtain ⟨_,haB,haLow,haP⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,hcB,hcLow,hcP⟩ := Finset.mem_filter.mp hc
  let L (e : E) := blockers ed (s\H) e
  have Hsub : i.biUnion (blockers ed s) ⊆ ({f}∪(L a∪L c) : Finset E) := by
    intro e he
    obtain ⟨j,hj,hB⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hS,hI⟩ := Finset.mem_filter.mp hB
    have HJ : j=a ∨ j=c := by simpa [i] using hj
    by_cases H₀ : e∈H
    · have HE : e∈blockers ed (s∩H) j :=
        Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hS,H₀⟩,hI⟩
      rcases HJ with rfl|rfl
      · rw [haB] at HE
        exact Finset.mem_union_left _ HE
      · rw [hcB] at HE
        exact Finset.mem_union_left _ HE
    · have HE : e∈L j := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hS,H₀⟩,hI⟩
      rcases HJ with rfl|rfl
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ HE)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ HE)
  have HU := Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun e _ _ => h0 e)
  have Hsum := sum_union_le_nonneg h h0 ({f} : Finset E) (L a∪L c)
  have HL := sum_union_le_nonneg h h0 (L a) (L c)
  have HE := near_optimum_exchange_bound ed h s i ε hne hs hOpt hm
  have HI : capacityPrice h i=h a+h c := by simp [capacityPrice,i,hac]
  rw [HI] at HE
  unfold capacityPrice at HE haLow hcLow
  rw [Finset.sum_singleton] at Hsum
  change (∑ e∈L a,h e)≤δ at haLow
  change (∑ e∈L c,h e)≤δ at hcLow
  linarith only [HU,Hsum,HL,HE,haLow,hcLow,haP,hcP,hf]

#print axioms gain_clean_partners_clique
end
end FKS
