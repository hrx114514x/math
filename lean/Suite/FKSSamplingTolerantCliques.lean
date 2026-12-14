import Suite.FKSSamplingRepeatedPivot

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def priceHigh (h : E→ℝ) (τ : ℝ) (s : Finset E) : Finset E :=
  s.filter (fun e => τ≤h e)

def priceLow (h : E→ℝ) (τ : ℝ) (s : Finset E) : Finset E :=
  s.filter (fun e => h e<τ)

def lowInterference (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (s : Finset E) (e : E) : ℝ :=
  ∑ f∈blockers ed (priceLow h τ s) e,h f

theorem weight_blockers_high_low (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s : Finset E) (e : E) :
    loss ed s h e = loss ed (priceHigh h τ s) h e + lowInterference ed h τ s e := by
  classical
  let H := blockers ed (priceHigh h τ s) e
  let L := blockers ed (priceLow h τ s) e
  have hHL : H∪L=blockers ed s e := by
    ext f
    simp only [H,L,blockers,priceHigh,priceLow,Finset.mem_union,Finset.mem_filter]
    by_cases hT : τ≤h f
    · simp [hT,not_lt_of_ge hT]
    · simp [hT,lt_of_not_ge hT]
  have hD : Disjoint H L := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have H' := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have L' := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    exact (not_lt_of_ge H') L'
  unfold loss lowInterference
  rw [← hHL,Finset.sum_union hD]
  ring

theorem tolerant_low_client_has_high_blocker (ed : E→Finset V) (h : E→ℝ)
    (s : Finset E) (e : E) (τ σ : ℝ) (hτ : 0<τ) (hσ : σ<1/2)
    (hne : ∀ e,(ed e).Nonempty) (he : τ≤h e)
    (hLow : lowInterference ed h τ s e≤σ*τ)
    (hTest : (∑ e∈insertionMove ed s {e},h e)≤(∑ e∈s,h e)+σ*τ) :
    (blockers ed (priceHigh h τ s) e).Nonempty := by
  classical
  by_contra H
  have Hempty := Finset.not_nonempty_iff_eq_empty.mp H
  have hB := approximate_insertion_loss_bound ed h s {e} hne (σ*τ) hTest
  simp only [Finset.sum_singleton,Finset.singleton_biUnion] at hB
  have hEq := weight_blockers_high_low ed h τ s e
  unfold loss at hEq
  rw [Hempty,Finset.sum_empty] at hEq
  have hT := mul_lt_mul_of_pos_right hσ hτ
  linarith only [hEq,hB,he,hLow,hT]

/-- Literal tolerant strict/tied clique implication in the sampling
    manuscript, using actual high pivots and low-price blockers. -/
theorem tolerant_strict_tied_conflict (ed : E→Finset V) (h : E→ℝ)
    (s : Finset E) (e g f : E) (τ σ ℓ : ℝ)
    (hτ : 0<τ) (hσ : 0<σ) (hne : ∀ e,(ed e).Nonempty) (hnon : ∀ e,0≤h e)
    (he : f∈blockers ed (priceHigh h τ s) e)
    (hg : f∈blockers ed (priceHigh h τ s) g)
    (heL : lowInterference ed h τ s e≤σ*τ) (hgL : lowInterference ed h τ s g≤σ*τ)
    (heStrict : loss ed (priceHigh h τ s) h e-h f/2 < -(ℓ+6*σ)*τ)
    (hgTied : loss ed (priceHigh h τ s) h g-h f/2≤ℓ*τ)
    (hTest : Disjoint (ed e) (ed g) →
      (∑ q∈insertionMove ed s {e,g},h q)≤(∑ q∈s,h q)+σ*τ) :
    (ed e∩ed g).Nonempty := by
  classical
  by_cases H : e=g
  · rw [H,Finset.inter_self]
    exact hne g
  by_contra hNo
  have hDis : Disjoint (ed e) (ed g) := by
    by_contra Hd
    exact hNo (Finset.not_disjoint_iff_nonempty_inter.mp Hd)
  have hPivot (j : E) (hj : j∈({e,g}:Finset E)) : f∈blockers ed s j := by
    have Hm : f∈blockers ed (priceHigh h τ s) j := by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      · have H := Finset.mem_singleton.mp hj
        exact H.symm ▸ hg
    obtain ⟨Hs,Hcl⟩ := Finset.mem_filter.mp Hm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp Hs).1,Hcl⟩
  have HI := approximate_common_pivot_deficit ed h s {e,g} hne hnon f
    ⟨e,Finset.mem_insert_self _ _⟩ hPivot (σ*τ) (hTest hDis)
  rw [Finset.card_pair H,Finset.sum_insert (by simp [H]),Finset.sum_singleton] at HI
  rw [weight_blockers_high_low ed h τ s e,weight_blockers_high_low ed h τ s g] at HI
  have hPos := mul_pos hσ hτ
  norm_num at HI
  nlinarith only [HI,heStrict,hgTied,heL,hgL,hPos]

/-- Three distinct tied clients cannot be inserted simultaneously.
    The caller only needs to certify the tested move upper bound
    when those three clients are truly disjoint. -/
theorem tolerant_ties_no_three (ed : E→Finset V) (h : E→ℝ)
    (s U : Finset E) (f : E) (τ σ ℓ : ℝ)
    (hU : U.card=3) (hPos : 0<τ) (hσ : σ≤1/1000) (hℓ : ℓ≤1/50)
    (hne : ∀ e,(ed e).Nonempty) (hnon : ∀ e,0≤h e) (hf : τ≤h f)
    (hP : ∀ e∈U,f∈blockers ed (priceHigh h τ s) e)
    (hL : ∀ e∈U,lowInterference ed h τ s e≤σ*τ)
    (hT : ∀ e∈U,loss ed (priceHigh h τ s) h e-h f/2≤ℓ*τ)
    (hTest : Matching ed U →
      (∑ q∈insertionMove ed s U,h q)≤(∑ q∈s,h q)+σ*τ) :
    ¬Matching ed U := by
  intro hM
  have hPivot (j : E) (hj : j∈U) : f∈blockers ed s j := by
    obtain ⟨Hs,Hcl⟩ := Finset.mem_filter.mp (hP j hj)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp Hs).1,Hcl⟩
  have HI := approximate_common_pivot_deficit ed h s U hne hnon f
    (Finset.card_pos.mp (by rw [hU]; decide)) hPivot (σ*τ) (hTest hM)
  have HMax (e : E) (he : e∈U) : loss ed s h e≤h f/2+(ℓ+σ)*τ := by
    rw [weight_blockers_high_low ed h τ s e]
    nlinarith only [hL e he,hT e he]
  have HB := Finset.sum_le_sum HMax
  rw [Finset.sum_const,nsmul_eq_mul,hU] at HB
  rw [hU] at HI
  norm_num at HI HB
  have Hσ := mul_le_mul_of_nonneg_right hσ hPos.le
  have Hℓ := mul_le_mul_of_nonneg_right hℓ hPos.le
  nlinarith only [HI,HB,Hσ,Hℓ,hPos,hf]

#print axioms tolerant_strict_tied_conflict
#print axioms tolerant_ties_no_three
end
end FKS
