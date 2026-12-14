import Suite.FKSSamplingRobustFlip
import Suite.FKSSamplingDirtyComponents

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingPrice (h : E→ℝ) (s : Finset E) : ℝ := ∑ e∈s,h e

def samplingComponentFlip (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s t : Finset E) (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) :
    Finset E :=
  samplingFlip ed h τ s (leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C)
    (rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C)

def InSamplingMoveList (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ) (m : Finset E) : Prop :=
  (0<P m) ∨
  (∃ s,0<P s ∧ ∃ U, U.card≤3 ∧ Matching ed U ∧ m=insertionMove ed s U) ∨
  (∃ s t,0<P s ∧ 0<P t ∧ ∃ τ>0, ∃ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
    m=samplingComponentFlip ed h τ s t C ∨ ∃ e,m=insertionMove ed (samplingComponentFlip ed h τ s t C) {e})

structure SamplingTests (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ)
    (Bad : Finset E→Prop) (τ Δ : ℝ) : Prop where
  insert : ∀ s,0<P s→¬Bad s→∀ U,U.card≤3→Matching ed U→
    (∀ e∈U,τ≤h e)→ samplingPrice h (insertionMove ed s U)≤samplingPrice h s+Δ
  flip : ∀ s t,0<P s→0<P t→¬Bad s→¬Bad t→
    ∀ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
      samplingPrice h (samplingComponentFlip ed h τ s t C)≤samplingPrice h s+Δ
  flipInsert : ∀ s t,0<P s→0<P t→¬Bad s→¬Bad t→
    ∀ C∈listedMatchingComponents ed (priceHigh h τ s) (priceHigh h τ t),
      ∀ e,τ≤h e→ samplingPrice h (insertionMove ed (samplingComponentFlip ed h τ s t C) {e})
        ≤samplingPrice h s+Δ

theorem singleton_sampling_matching (ed : E→Finset V) (e : E) : Matching ed {e} := by
  intro f hf g hg hne
  simp only [Finset.mem_singleton] at hf hg
  exact (hne (hf.trans hg.symm)).elim

theorem pair_sampling_matching (ed : E→Finset V) (f g : E) (hd : Disjoint (ed f) (ed g)) :
    Matching ed {f,g} := by
  intro a ha b hb hne
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hne rfl).elim
  · exact hd
  · exact hd.symm
  · exact (hne rfl).elim

theorem sampling_pair_card_le_three (f g : E) : ({f,g}:Finset E).card≤3 := by
  have ht : ({f,g}:Finset E).card≤2 := (Finset.card_insert_le f {g}).trans
    (by simp [Finset.card_singleton])
  omega

theorem tests_from_sampling_price_cap (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ)
    (Bad : Finset E→Prop) (τ Δ μ lam ξ : ℝ) (hτ : 0<τ)
    (hBad : ∀ s,¬Bad s→μ-ξ/2≤samplingPrice h s)
    (hCap : ∀ m,InSamplingMoveList ed h P m→samplingPrice h m≤μ+lam)
    (hBounds : lam+ξ/2≤Δ) :
    SamplingTests ed h P Bad τ Δ := by
  refine ⟨?_,?_,?_⟩
  · intro s hs hb U hU hMatch _
    have H := hCap _ (Or.inr (Or.inl ⟨s,hs,U,hU,hMatch,rfl⟩))
    linarith only [hBad s hb,hBounds,H]
  · intro s t hs ht hbs _ C hC
    have H := hCap _ (Or.inr (Or.inr ⟨s,t,hs,ht,τ,hτ,C,hC,Or.inl rfl⟩))
    linarith only [hBad s hbs,hBounds,H]
  · intro s t hs ht hbs _ C hC e _
    have H := hCap _ (Or.inr (Or.inr ⟨s,t,hs,ht,τ,hτ,C,hC,Or.inr ⟨e,rfl⟩⟩))
    linarith only [hBad s hbs,hBounds,H]

#print axioms tests_from_sampling_price_cap
end
end FKS
