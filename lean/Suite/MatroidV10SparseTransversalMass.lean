import Suite.MatroidV10TwoMatroidIntersection
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E]

/-- Fractional representative law for one actual transversal summand,
obtained by averaging matchings of an exact finite rank law. -/
theorem sparse_transversal_fractional_representatives
    (r : Finset E → ℕ) (h0 : r ∅=0) (hc : ∀ S,r S≤S.card)
    (hm : ∀ ⦃S T⦄,S⊆T → r S≤r T)
    (hs : ∀ S T,r (S∪T)+r (S∩T)≤r S+r T)
    (adj : E → V → Prop)
    (hMatch : ∀ S,r S=S.card → ∃ a : E → Option V,
      Set.InjOn a (↑S : Set E) ∧ ∀ e∈S,∃ v, a e=some v ∧ adj e v)
    (x : E → ℝ) (hx : ∀ e,0≤x e) (hFeas : ∀ S,rankLoad x S≤r S) :
    ∃ m : E → V → ℝ, (∀ e v,0≤m e v) ∧
      (∀ e v, 0<m e v → adj e v) ∧
      (∀ e, (∑ v : V,m e v)=x e) ∧ (∀ v,(∑ e : E,m e v)≤1) := by
  classical
  let rank : Bool → Finset E → ℕ := fun _ => r
  have hLaw : x∈Critical.LawHull (commonRankIndependent rank) :=
    two_matroid_common_rank_law rank (fun _ => h0) (fun _ => hc) (fun _ => hm)
      (fun _ => hs) x ⟨hx,fun _ => hFeas⟩
  obtain ⟨p,hp,hMarg⟩ := hLaw
  have hA (S : Finset E) : ∃ a : E → Option V, 0<p S →
      Set.InjOn a (↑S : Set E) ∧ ∀ e∈S,∃ v,a e=some v ∧ adj e v := by
    by_cases h : 0<p S
    · obtain ⟨a,ha⟩ := hMatch S (hp.2.2 S h false)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨fun _ => none,fun hh => False.elim (h hh)⟩
  choose a ha using hA
  let m (e : E) (v : V) := ∑ S : Finset E, if e∈S ∧ a S e=some v then p S else 0
  refine ⟨m,fun e v => Finset.sum_nonneg (fun S _ => by split <;> simp [hp.1]),?_,?_,?_⟩
  · intro e v h
    by_contra hn
    have hZero : m e v=0 := by
      apply Finset.sum_eq_zero
      intro S _
      by_cases hA : e∈S ∧ a S e=some v
      · rw [if_pos hA]
        apply le_antisymm _ (hp.1 S)
        by_contra! hh
        obtain ⟨u,hu,hadj⟩ := (ha S hh).2 e hA.1
        exact hn (Option.some.inj (hu.symm.trans hA.2) ▸ hadj)
      · rw [if_neg hA]
    linarith
  · intro e
    unfold m
    rw [Finset.sum_comm,← hMarg e]
    unfold Critical.marginal
    apply Finset.sum_congr rfl
    intro S _
    by_cases hP : 0<p S
    · by_cases he : e∈S
      · obtain ⟨v,hv,_⟩ := (ha S hP).2 e he
        simp [he,hv,Finset.sum_ite_eq']
      · simp [he]
    · have hz : p S=0 := le_antisymm (le_of_not_gt hP) (hp.1 S)
      simp [hz]
  · intro v
    unfold m
    rw [Finset.sum_comm,← hp.2.1]
    apply Finset.sum_le_sum
    intro S _
    by_cases hP : 0<p S
    · by_cases hE : ∃ e∈S,a S e=some v
      · obtain ⟨e,he,hv⟩ := hE
        have hEq (f : E) : (f∈S ∧ a S f=some v) ↔ f=e := by
          constructor
          · rintro ⟨hf,hf'⟩
            exact (ha S hP).1 hf he (hf'.trans hv.symm)
          · rintro rfl
            exact ⟨he,hv⟩
        simp [hEq,Finset.sum_ite_eq']
      · have hEq (f : E) : ¬(f∈S ∧ a S f=some v) := fun h => hE ⟨f,h.1,h.2⟩
        simp [hEq,hp.1]
    · have hz : p S=0 := le_antisymm (le_of_not_gt hP) (hp.1 S)
      simp [hz]

#print axioms sparse_transversal_fractional_representatives
end
end MatroidBounds
