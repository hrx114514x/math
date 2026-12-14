import Suite.MatroidV10CriticalDeletion
import Suite.MatroidV10CriticalLaw
import Suite.MatroidV10ParallelDistinct

namespace MatroidBounds
open Set
noncomputable section
set_option maxHeartbeats 400000

structure FiniteRankAxioms {E C : Type} [DecidableEq E] (r : C → Finset E → ℕ) : Prop where
  zero : ∀ c, r c ∅ = 0
  cardLe : ∀ c F, r c F ≤ F.card
  singleton : ∀ c e, r c {e} = 1
  mono : ∀ c, ∀ ⦃A B⦄, A ⊆ B → r c A ≤ r c B
  submod : ∀ c A B, r c (A ∪ B) + r c (A ∩ B) ≤ r c A + r c B

namespace FiniteRankAxioms
variable {E C : Type} [DecidableEq E] {r : C → Finset E → ℕ}

theorem step (h : FiniteRankAxioms r) (c : C) (A : Finset E) (e : E) :
    r c (insert e A) ≤ r c A + 1 := by
  have hs := h.submod c A {e}
  have he : A ∪ ({e} : Finset E) = insert e A := by
    ext a
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [he,h.singleton] at hs
  omega

theorem eraseIndependent (h : FiniteRankAxioms r) (S : Finset E) (e : E)
    (hS : commonRankIndependent r S) : commonRankIndependent r (S.erase e) :=
  fun c => independent_rank_subsets (r c) (h.cardLe c) (h.step c) S (S.erase e)
    (Finset.erase_subset _ _) (hS c)

theorem forDeletion (h : FiniteRankAxioms r) (e : E) : FiniteRankAxioms (deleteRanks r e) := by
  classical
  constructor
  · intro c
    simpa [deleteRanks] using h.zero c
  · intro c S
    simpa [deleteRanks] using h.cardLe c (S.map (deleteEmbedding e))
  · intro c a
    simpa [deleteRanks] using h.singleton c ((deleteEmbedding e) a)
  · intro c A B hAB
    exact h.mono c (Finset.map_subset_map.mpr hAB)
  · intro c A B
    simpa [deleteRanks,Finset.map_union,Finset.map_inter] using
      h.submod c (A.map (deleteEmbedding e)) (B.map (deleteEmbedding e))
end FiniteRankAxioms

def RankFailureAt (C : Type) (β : ℝ) (n : ℕ) : Prop :=
  ∃ (E : Type) (d : DecidableEq E) (f : Fintype E),
    letI := d
    letI := f
    Fintype.card E = n ∧
      ∃ r : C → Finset E → ℕ, FiniteRankAxioms r ∧
        ∃ x ∈ commonRankSet r, (fun e => x e/β) ∉ Critical.LawHull (commonRankIndependent r)

/-- Starting from any genuinely failed matroid rank instance, choose a
    smallest ground set and obtain a positive extreme fractional vector
    and an exact normalized common maximum-price distribution. -/
theorem critical_law_of_rank_failure {E C : Type}
    [Fintype E] [DecidableEq E] [Finite C] [Nonempty C]
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (β : ℝ) (hβ : 0 < β)
    (hf : ∃ x ∈ commonRankSet r, (fun e => x e/β) ∉ Critical.LawHull (commonRankIndependent r)) :
    ∃ (G : Type) (d : DecidableEq G) (f : Fintype G),
      letI := d
      letI := f
      ∃ (R : C → Finset G → ℕ) (x : G → ℝ) (τ : ℝ) (q : G → ℝ) (p : Finset G → ℝ),
        FiniteRankAxioms R ∧ x ∈ (commonRankSet R).extremePoints ℝ ∧
        β < τ ∧ (∀ e, 0 < x e) ∧ (∀ e, 0 < q e) ∧ Critical.Law (commonRankIndependent R) p ∧
        Critical.objective q x = τ ∧ (∀ e, Critical.marginal p e = x e/τ) ∧
        (∀ m, commonRankIndependent R m → Critical.matchingScore q m ≤ 1) ∧
        (∀ m, 0 < p m → Critical.matchingScore q m = 1) := by
  classical
  have hN : ∃ n, RankFailureAt C β n :=
    ⟨Fintype.card E,E,‹DecidableEq E›,‹Fintype E›,rfl,r,hr,hf⟩
  obtain ⟨G,d,f,hG,R,hR,hn⟩ := Nat.find_spec hN
  letI := d
  letI := f
  obtain ⟨x,hx,hbad⟩ := commonRankSet_extreme_failure R hR.cardLe β hn
  have hdel (e : G) : (fun i => if i=e then 0 else x i/β) ∈
      Critical.LawHull (commonRankIndependent R) := by
    apply commonRank_delete_law R β x hx.1 e
    intro y hy
    apply Classical.byContradiction
    intro hFail
    have hCard : Fintype.card {i : G // i ≠ e} < Nat.find hN := by
      rw [← hG]
      exact Fintype.card_subtype_lt (x := e) (fun h => h rfl)
    exact Nat.find_min hN hCard ⟨{i : G // i ≠ e},inferInstance,inferInstance,rfl,
      deleteRanks R e,hR.forDeletion e,y,hy,hFail⟩
  have he : commonRankIndependent R ∅ := by intro c; simpa using hR.zero c
  have hSingleton (e : G) : commonRankIndependent R {e} := by intro c; simpa using hR.singleton c e
  obtain ⟨τ,q,p,hτ,hp,hq,hLaw,hVal,hmarg,hb,hSupp⟩ := Critical.normalized_critical_law
    (commonRankIndependent R) he hSingleton hR.eraseIndependent x hx.1.1 β hβ hbad hdel
  exact ⟨G,d,f,R,x,τ,q,p,hR,hx,hτ,hp,hq,hLaw,hVal,hmarg,hb,hSupp⟩

#print axioms critical_law_of_rank_failure
end
end MatroidBounds
