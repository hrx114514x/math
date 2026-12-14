import Suite.FKSGroupGainCleanCover

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {h : E→ℝ} {s t a b : Finset E} {τ σ ℓ : ℝ}

/-- Concrete retained, nondeleted two-edge leaves at one pivot.
This structure records exactly the information needed for the
clean component's upper cost bound. -/
structure GainLiveStar
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) where
  pivot : E
  live : Finset E
  center : V
  leaf : E→V
  pivot_mem : pivot∈a
  low_rank : (ed pivot).card<live.card
  form : ∀ e∈live,(ed e).card=2 ∧ ed e={center,leaf e}
  kept : ∀ e∈live,A.kept c e ∧ A.pivot e=pivot
  clean_incoming : ∀ e∈live,e∈T.active ∧ lowInterference ed h τ t e≤σ*τ
  post_test : ∀ e∈live,(∑ u∈insertionMove ed (samplingFlip ed h τ s a b) {e},h u)≤(∑ u∈s,h u)+σ*τ
  missing_center : ∀ g∈priceHigh h τ t,center∉ed g

theorem GainLiveStar.cover_mem (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (K : GainLiveStar C A T c) (ht : Matching ed t)
    (e : E) (he : e∈K.live) :
    ∃ q∈b,blockers ed (priceHigh h τ t) e={q} ∧ K.leaf e∈ed q :=
  C.retained_leaf_cover A T c K.pivot e K.center (K.leaf e) K.pivot_mem ht
    (K.form e he).2 (K.kept e he).1 (K.kept e he).2 (K.clean_incoming e he).1
    (K.clean_incoming e he).2 K.missing_center (K.post_test e he)

theorem GainLiveStar.ground (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c : E→Option V) (K : GainLiveStar C A T c) (ht : Matching ed t)
    (hi : Function.Injective ed) :
    K.center∈ed K.pivot ∧ ∀ e∈K.live,ed e⊆(a.biUnion ed)∪(b.biUnion ed) := by
  have Hc := A.gain_retained_center_on_small_pivot c K.pivot K.live K.center K.leaf
    hi K.low_rank (fun e he=>(K.form e he).2) K.kept
  refine ⟨Hc,fun e he v hv=>?_⟩
  have H := (K.form e he).2
  rw [H] at hv
  rcases (by simpa using hv : v=K.center∨v=K.leaf e) with rfl|rfl
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K.pivot,K.pivot_mem,Hc⟩)
  · obtain ⟨q,hq,_,hqv⟩ := K.cover_mem C A T c ht e he
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hqv⟩)

/-- No simultaneous actual robust six-leaf charges on the opposed
223 lists. Both live collections are forced into the literal
nine-point ground union of the sampled connected component. -/
theorem GainCleanComponent.two_six_leaf_exclusion
    (C : GainCleanComponent ed h τ σ s t a b)
    (A : TolerantSamplingDraw ed h s τ σ ℓ) (T : TolerantSamplingDraw ed h t τ σ ℓ)
    (c d : E→Option V) (K : GainLiveStar C A T c) (Q : GainLiveStar C.symm T A d)
    (hs : Matching ed s) (ht : Matching ed t)
    (hli : LinearIndependent ℝ (fun e : E=>fun v : V=>incidence ed v e))
    (hK : 6≤K.live.card) (hQ : 6≤Q.live.card)
    (hRank : (∑ e∈a,(ed e).card)+(∑ e∈b,(ed e).card)≤14)
    (hLinks : 5≤(componentLinks ed a b).card) : False := by
  have hInj : Function.Injective ed := by
    intro e f H
    apply hli.injective
    funext v
    simp [incidence,H]
  obtain ⟨hcK,hGroundK⟩ := K.ground C A T c ht hInj
  obtain ⟨hcQ,hGroundQ⟩ := Q.ground C.symm T A d hs hInj
  have hNE : K.center≠Q.center := fun H=>K.missing_center Q.pivot (C.right Q.pivot_mem) (H.symm ▸ hcQ)
  have HK := linked_matching_ground_limit ed a b
    (matching_subset (C.left.trans (Finset.filter_subset _ _)) hs)
    (matching_subset (C.right.trans (Finset.filter_subset _ _)) ht)
  apply two_six_leaf_stars_not_on_nine ed K.live Q.live K.center Q.center ((a.biUnion ed)∪(b.biUnion ed))
    hli hNE hK hQ (by omega)
  · intro e he
    exact ⟨(K.form e he).1,by simp [(K.form e he).2]⟩
  · intro e he
    exact ⟨(Q.form e he).1,by simp [(Q.form e he).2]⟩
  · intro e he
    rcases Finset.mem_union.mp he with HE|HE
    · exact hGroundK e HE
    · rw [Finset.union_comm]
      exact hGroundQ e HE

#print axioms GainCleanComponent.two_six_leaf_exclusion
end
end FKS
