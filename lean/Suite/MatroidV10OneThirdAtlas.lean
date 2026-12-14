import Suite.MatroidV10OneThirdClients

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E] [Nonempty C]

def halfGroupLabel
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (S : Finset E) (f : E) (u : Option (HalfPriceClient r q S f)) (c : C) : RankSlot r hr S c :=
  match u with
  | none => Sum.inl f
  | some u => halfPriceLabel r hr q S f u c

theorem halfGroupLabel_intersect
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e) (S : Finset E) (hS : commonRankIndependent r S)
    (f : E) (hf : f ∈ S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (u v : Option (HalfPriceClient r q S f))
    (hdi : ∀ a b, u = some a → v=some b → a=b ∨ a.item ≠ b.item) :
    ∃ c, halfGroupLabel r hr q S f u c = halfGroupLabel r hr q S f v c := by
  classical
  cases u with
  | none =>
    cases v with
    | none => exact ⟨Classical.choice inferInstance,rfl⟩
    | some b =>
      obtain ⟨c,hc⟩ := b.hasCenter
      exact ⟨c,(halfPriceLabel_center r hr q S f b c f hc).symm⟩
  | some a =>
    cases v with
    | none =>
      obtain ⟨c,hc⟩ := a.hasCenter
      exact ⟨c,halfPriceLabel_center r hr q S f a c f hc⟩
    | some b => exact half_price_clients_intersect r hr q hq S hS f hf hopt a b (hdi a b rfl rfl)

/-- The complete shared atlas for actual Part II retention decisions. -/
theorem half_price_actual_common_atlas
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e) (S : Finset E) (hS : commonRankIndependent r S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (kept : E → Option E)
    (hkept : ∀ e f, kept e = some f → f ∈ S ∧
      (e=f ∨ ∃ u : HalfPriceClient r q S f, u.item = e)) :
    ∃ L : (e : E) → (c : C) → RankSlot r hr S c,
      (∀ e f, kept e = some f → ∀ c p, L e c = Sum.inl p → r c {e,p} ≤ 1) ∧
      (∀ e f, kept e = some f → ∀ c o, L e c = Sum.inr o →
        ∃ h, Quotient.mk (contractedParallel (r c) S (hr.mono c) (hr.submod c))
          (⟨e,h⟩ : {e : E // r c (insert e S) = r c S + 1}) = o) ∧
      (∀ e g f, kept e = some f → kept g = some f → ∃ c, L e c = L g c) := by
  classical
  have hClient (e f : E) (h : kept e = some f) :
      ∃ v : Option (HalfPriceClient r q S f),
        v = none ∧ e=f ∨ ∃ u : HalfPriceClient r q S f, v = some u ∧ u.item = e := by
    rcases (hkept e f h).2 with h | ⟨u,he⟩
    · exact ⟨none,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨some u,Or.inr ⟨u,rfl,he⟩⟩
  let client (e f : E) (h : kept e = some f) := (hClient e f h).choose
  let Label (e : E) (c : C) :=
    match h : kept e with
    | none => Sum.inl e
    | some f => halfGroupLabel r hr q S f (client e f h) c
  have hLab (e f : E) (h : kept e = some f) (c : C) :
      Label e c = halfGroupLabel r hr q S f (client e f h) c := by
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
        ∃ u : HalfPriceClient r q S f, client e f h = some u ∧ u.item=e :=
    (hClient e f h).choose_spec
  have hItem (e f : E) (h : kept e = some f) (u : HalfPriceClient r q S f)
      (hu : client e f h = some u) : u.item = e := by
    rcases hspec e f h with ⟨hn,_⟩ | ⟨v,hv,he⟩
    · rw [hu] at hn
      cases hn
    · rw [hu] at hv
      cases Option.some.inj hv
      exact he
  refine ⟨Label,?_,?_,?_⟩
  · intro e f h c p hp
    rw [hLab e f h] at hp
    rcases hspec e f h with ⟨hv,he⟩ | ⟨u,hu,he⟩
    · rw [hv] at hp
      change Sum.inl f = Sum.inl p at hp
      rw [← Sum.inl.inj hp,he]
      simpa using (hr.singleton c f).le
    · rw [hu] at hp
      change halfPriceLabel r hr q S f u c = Sum.inl p at hp
      cases hc : u.piv c with
      | none => rw [halfPriceLabel_outside r hr q S f u c hc] at hp; cases hp
      | some a =>
        rw [halfPriceLabel_center r hr q S f u c a hc] at hp
        have hEq : a = p := Sum.inl.inj hp
        subst p
        rw [Finset.pair_comm,← he]
        exact (u.somePivot c a hc).2.2.2.2
  · intro e f h c o ho
    rw [hLab e f h] at ho
    rcases hspec e f h with ⟨hv,_⟩ | ⟨u,hu,he⟩
    · simp [hv,halfGroupLabel] at ho
    · rw [hu] at ho
      change halfPriceLabel r hr q S f u c = Sum.inr o at ho
      cases hc : u.piv c with
      | none =>
        rw [halfPriceLabel_outside r hr q S f u c hc] at ho
        rw [← he]
        exact ⟨u.freePivot c hc,Sum.inr.inj ho⟩
      | some a => rw [halfPriceLabel_center r hr q S f u c a hc] at ho; cases ho
  · intro e g f he hg
    by_cases hSame : e=g
    · subst g
      exact ⟨Classical.choice inferInstance,rfl⟩
    obtain ⟨c,hc⟩ := halfGroupLabel_intersect r hr q hq S hS f (hkept e f he).1 hopt
      (client e f he) (client g f hg)
      (fun u v hu hv => Or.inr (by rw [hItem e f he u hu,hItem g f hg v hv]; exact hSame))
    refine ⟨c,?_⟩
    rw [hLab e f he,hLab g f hg]
    exact hc

#print axioms half_price_actual_common_atlas
end
end MatroidBounds
