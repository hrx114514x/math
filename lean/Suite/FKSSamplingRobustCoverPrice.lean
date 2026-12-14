import Suite.FKSSamplingRobustActivation

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem missing_center_single_cover (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (t : Finset E) (e : E) (v w : V)
    (he : ed e={v,w}) (hτ : 0<τ) (hσ : σ<1/2) (hE : τ≤h e)
    (hne : ∀ e,(ed e).Nonempty) (ht : Matching ed t)
    (hMiss : ∀ f∈priceHigh h τ t,v∉ed f)
    (hLow : lowInterference ed h τ t e≤σ*τ)
    (hTest : (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+σ*τ) :
    ∃ g∈priceHigh h τ t, blockers ed (priceHigh h τ t) e={g} ∧ w∈ed g := by
  classical
  obtain ⟨g,hG⟩ := tolerant_low_client_has_high_blocker ed h t e τ σ hτ hσ hne hE hLow hTest
  have HH (f : E) (hf : f∈blockers ed (priceHigh h τ t) e) :
      f∈priceHigh h τ t ∧ w∈ed f := by
    obtain ⟨hfH,hfB⟩ := Finset.mem_filter.mp hf
    obtain ⟨u,hu⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hfB
    have H := (Finset.mem_inter.mp hu).1
    rw [he] at H
    rcases Finset.mem_insert.mp H with rfl | H
    · exact False.elim (hMiss f hfH (Finset.mem_inter.mp hu).2)
    · have HW := Finset.mem_singleton.mp H
      exact ⟨hfH,HW ▸ (Finset.mem_inter.mp hu).2⟩
  have ⟨hGH,hGw⟩ := HH g hG
  refine ⟨g,hGH,?_,hGw⟩
  ext f
  simp only [Finset.mem_singleton]
  refine ⟨fun hf => ?_,fun H => H.symm ▸ hG⟩
  obtain ⟨hfH,hfW⟩ := HH f hf
  by_cases Hd : f=g
  · exact Hd
  · exfalso
    exact (Finset.disjoint_left.mp (ht f (Finset.mem_filter.mp hfH).1 g
      (Finset.mem_filter.mp hGH).1 Hd)) hfW hGw

/-- The strict separation of true covering price from every other high
    blocker, with the exact 0.47 τ margin in the sampling manuscript. -/
theorem robust_cover_price_separates (ed : E→Finset V) (h : E→ℝ) (τ σ ℓ : ℝ)
    (s t : Finset E) (e f g r : E)
    (hτ : 0<τ) (hσ : σ≤1/1000) (hℓ : ℓ≤1/50)
    (hne : ∀ e,(ed e).Nonempty) (hp : ∀ e,0≤h e)
    (hF : τ≤h f) (hf : f∈blockers ed (priceHigh h τ s) e)
    (hr : r∈blockers ed (priceHigh h τ s) e) (hrf : r≠f)
    (hg : blockers ed (priceHigh h τ t) e={g})
    (hWeak : loss ed (priceHigh h τ s) h e-h f/2≤ℓ*τ)
    (hLow : lowInterference ed h τ t e≤σ*τ)
    (hIns : (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+σ*τ) :
    h r+(47/100)*τ < h g := by
  have HI := single_insert_price_eq ed h t e (hne e)
  have HT := weight_blockers_high_low ed h τ t e
  unfold loss at HT
  rw [hg,Finset.sum_singleton] at HT
  have HR : h r≤∑ j∈(blockers ed (priceHigh h τ s) e).erase f,h j :=
    Finset.single_le_sum (fun j _ => hp j) (Finset.mem_erase.mpr ⟨hrf,hr⟩)
  have HF := Finset.sum_erase_add (blockers ed (priceHigh h τ s) e) h hf
  unfold loss at hWeak
  have HL := mul_le_mul_of_nonneg_right hℓ hτ.le
  have HS := mul_le_mul_of_nonneg_right hσ hτ.le
  linarith only [HI,HT,HR,HF,hWeak,hLow,hIns,HL,HS,hF,hτ]

#print axioms missing_center_single_cover
#print axioms robust_cover_price_separates
end
end FKS
