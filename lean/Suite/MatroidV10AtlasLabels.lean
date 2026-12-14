import Suite.MatroidV10GroupSelection

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Nonempty C]

abbrev RankSlot (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (S : Finset E) (c : C) :=
  Sum E (Quotient (contractedParallel (r c) S (hr.mono c) (hr.submod c)))

/-- One global color atlas, with compatible labels shared across all pivot
    groups. Singleton groups and coincident labels are handled exactly. -/
theorem actual_common_group_atlas_labels
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (hq : ∀ e, 0 < q e) (S : Finset E) (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (kept : E → Option E)
    (hkept : ∀ e f, kept e = some f → f ∈ S ∧
      (e=f ∨ (q e=q f ∧ ∃ u : SimpleClient r S f, u.item = e))) :
    ∃ L : (e : E) → (c : C) → RankSlot r hr S c,
      (∀ e f, kept e = some f → ∀ c p, L e c = Sum.inl p → r c {e,p} ≤ 1) ∧
      (∀ e f, kept e = some f → ∀ c o, L e c = Sum.inr o →
        ∃ h, Quotient.mk (contractedParallel (r c) S (hr.mono c) (hr.submod c))
          (⟨e,h⟩ : {e : E // r c (insert e S) = r c S + 1}) = o) ∧
      (∀ e g f, kept e = some f → kept g = some f → ∃ c, L e c = L g c) := by
  classical
  have hClient (e f : E) (h : kept e = some f) :
      ∃ v : Option (SimpleClient r S f),
        v = none ∧ e=f ∨ ∃ u : SimpleClient r S f, v = some u ∧ u.item = e ∧ q e = q f := by
    rcases (hkept e f h).2 with h | ⟨hq,u,he⟩
    · exact ⟨none,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨some u,Or.inr ⟨u,rfl,he,hq⟩⟩
  let client (e f : E) (h : kept e = some f) := (hClient e f h).choose
  let Label (e : E) (c : C) :=
    match h : kept e with
    | none => Sum.inl e
    | some f => choosePivotLabel r S hr.mono hr.submod f (client e f h) c
  have hLab (e f : E) (h : kept e = some f) (c : C) :
      Label e c = choosePivotLabel r S hr.mono hr.submod f (client e f h) c := by
    unfold Label
    split
    · rename_i he
      rw [h] at he
      cases he
    · rename_i g hg
      rw [h] at hg
      cases Option.some.inj hg
      rfl
  have hspec (e f : E) (h : kept e = some f) :
      client e f h = none ∧ e=f ∨
        ∃ u : SimpleClient r S f, client e f h = some u ∧ u.item=e ∧ q e=q f :=
    (hClient e f h).choose_spec
  have hItem (e f : E) (h : kept e = some f) (u : SimpleClient r S f)
      (hu : client e f h = some u) : u.item = e ∧ q e = q f := by
    rcases hspec e f h with ⟨hn,_⟩ | ⟨v,hv,he,hq'⟩
    · rw [hu] at hn
      cases hn
    · rw [hu] at hv
      cases Option.some.inj hv
      exact ⟨he,hq'⟩
  refine ⟨Label,?_,?_,?_⟩
  · intro e f h c p hp
    rw [hLab e f h] at hp
    rcases hspec e f h with ⟨hv,he⟩ | ⟨u,hu,he,_⟩
    · rw [hv] at hp
      change Sum.inl f = Sum.inl p at hp
      rw [← Sum.inl.inj hp,he]
      simpa using (hr.singleton c f).le
    · rw [hu] at hp
      by_cases hc : c=u.blocker
      · simp [choosePivotLabel,hc] at hp
        subst p
        rw [Finset.pair_comm,← he,hc]
        exact u.parallel.2.2
      · simp [choosePivotLabel,hc] at hp
  · intro e f h c o ho
    rw [hLab e f h] at ho
    rcases hspec e f h with ⟨hv,_⟩ | ⟨u,hu,he,_⟩
    · simp [hv,choosePivotLabel] at ho
    · rw [hu] at ho
      by_cases hc : c=u.blocker
      · simp [choosePivotLabel,hc] at ho
      · have hq0 : Quotient.mk (contractedParallel (r c) S (hr.mono c) (hr.submod c))
            ⟨u.item,u.free c hc⟩ = o := by simpa [choosePivotLabel,hc] using ho
        rw [← he]
        exact ⟨u.free c hc,hq0⟩
  · intro e g f he hg
    by_cases hSame : e=g
    · subst g
      exact ⟨Classical.choice inferInstance,rfl⟩
    obtain ⟨c,hc⟩ := actual_group_clients_intersect r q hr.mono hr.submod hr.cardLe
      hr.step S f (hkept e f he).1 (hq f) hS hopt (client e f he) (client g f hg)
      (fun u hu => by rw [(hItem e f he u hu).1]; exact (hItem e f he u hu).2)
      (fun u hu => by rw [(hItem g f hg u hu).1]; exact (hItem g f hg u hu).2)
      (fun u v hu hv => Or.inr (by rw [(hItem e f he u hu).1,(hItem g f hg v hv).1]; exact hSame))
    refine ⟨c,?_⟩
    rw [hLab e f he,hLab g f hg]
    exact hc

#print axioms actual_common_group_atlas_labels
end
end MatroidBounds
