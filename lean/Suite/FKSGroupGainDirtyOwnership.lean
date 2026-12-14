import Suite.FKSGroupGainDirtyMargin

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {P : Type} [DecidableEq P]

/-- Take the actual neighbor as the owner of a two-edge leaf whose link
has no large-rank reserve. Everything else owns itself. Fiber size at
most five follows from the real degree bound, not an assumed
disjoint grouping. -/
theorem gain_dirty_neighbor_grouping
    (vert : Finset P) (nbr : P→Finset P) (rank : P→ℕ) (penalty : P→ℝ) (links : ℕ)
    (hR : ∀ e∈vert,2≤rank e) (hSub : ∀ e∈vert,nbr e⊆vert)
    (hHit : ∀ e∈vert,(nbr e).Nonempty)
    (hSym : ∀ e∈vert,∀ f∈nbr e,e∈nbr f)
    (hDegree : ∀ e∈vert,(nbr e).card≤rank e)
    (hLeaf : ∀ e∈vert,∀ f∈nbr e,(nbr e).card=1→2≤(nbr f).card)
    (hFee : ∀ e∈vert,penalty e≤1)
    (hRankPaid : ∀ e∈vert,3≤rank e→penalty e≤1-1/21)
    (hTwoPaid : ∀ e∈vert,rank e=2→2≤(nbr e).card→penalty e≤1-1/21)
    (hReservePaid : ∀ e∈vert,∀ f∈nbr e,rank e=2→(nbr e).card=1→5≤rank f→penalty e≤1-1/21)
    (hConn : vert.card≤links+1) :
    let ν := 2*(links:ℝ)-(vert.card:ℝ)
    ν/20000-2≤ν-(∑ v∈vert,penalty v) := by
  classical
  let unpaid (e : P) := e∈vert ∧ rank e=2 ∧ (nbr e).card=1 ∧ ∀ f∈nbr e,rank f≤4
  let paid := vert.filter (fun e=>¬unpaid e)
  let owner (e : P) := if H : unpaid e then (hHit e H.1).choose else e
  have hOwned (e : P) (he : unpaid e) : owner e∈nbr e := by
    unfold owner
    rw [dif_pos he]
    exact (hHit e he.1).choose_spec
  have hPay (e : P) (he : e∈paid) : penalty e≤1-1/21 := by
    obtain ⟨hV,hN⟩ := Finset.mem_filter.mp he
    by_cases h3 : 3≤rank e
    · exact hRankPaid e hV h3
    have h2 : rank e=2 := by have H := hR e hV; omega
    by_cases hD : 2≤(nbr e).card
    · exact hTwoPaid e hV h2 hD
    have hOne : (nbr e).card=1 := by have H := (hHit e hV).card_pos; omega
    have H : ¬∀ f∈nbr e,rank f≤4 := fun H=>hN ⟨hV,h2,hOne,H⟩
    push_neg at H
    obtain ⟨f,hf,hF⟩ := H
    exact hReservePaid e hV f hf h2 hOne (by omega)
  have hOwn (e : P) (he : e∈vert) : owner e∈paid := by
    by_cases H : unpaid e
    · have hM := hOwned e H
      refine Finset.mem_filter.mpr ⟨hSub e he hM,?_⟩
      intro H'
      have HH := hLeaf e he (owner e) hM H.2.2.1
      have HH' := H'.2.2.1
      omega
    · unfold owner
      rw [dif_neg H]
      exact Finset.mem_filter.mpr ⟨he,H⟩
  have hCap (p : P) (hp : p∈paid) : (vert.filter (fun v=>owner v=p)).card≤5 := by
    by_cases hHigh : 5≤rank p
    · have Hsub : vert.filter (fun v=>owner v=p)⊆{p} := by
        intro v hv
        obtain ⟨hV,hO⟩ := Finset.mem_filter.mp hv
        apply Finset.mem_singleton.mpr
        by_cases H : unpaid v
        · have HH := H.2.2.2 (owner v) (hOwned v H)
          rw [hO] at HH
          omega
        · simpa only [owner,dif_neg H] using hO
      exact (Finset.card_le_card Hsub).trans (by simp)
    · have Hsub : vert.filter (fun v=>owner v=p)⊆insert p (nbr p) := by
        intro v hv
        obtain ⟨hV,hO⟩ := Finset.mem_filter.mp hv
        by_cases H : unpaid v
        · have HH := hSym v hV (owner v) (hOwned v H)
          rw [hO] at HH
          exact Finset.mem_insert_of_mem HH
        · have HE : v=p := by simpa only [owner,dif_neg H] using hO
          exact Finset.mem_insert.mpr (Or.inl HE)
      have H' := (Finset.card_le_card Hsub).trans (Finset.card_insert_le p (nbr p))
      have H'' := hDegree p (Finset.mem_filter.mp hp).1
      omega
  exact gain_dirty_grouped_margin vert paid owner penalty links (Finset.filter_subset _ _)
    hOwn hCap hFee hPay hConn

#print axioms gain_dirty_neighbor_grouping
end
end FKS
