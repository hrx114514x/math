import Suite.MatroidV10CriticalRankSet
import Suite.MatroidV22RainbowModel

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def SparseRainbowFailureAt (C B : Type) [Fintype C] [Fintype B] [DecidableEq B]
    (β : ℝ) (n : ℕ) : Prop :=
  ∃ (G : Type) (d : DecidableEq G) (f : Fintype G),
    letI := d
    letI := f
    Fintype.card G=n ∧ ∃ M : SparseRainbowModel G C B,
      ∃ x∈commonRankSet M.r, (fun a => x a/β) ∉ Critical.LawHull (commonRankIndependent M.r)

/-- A genuinely failed sparse instance gives a possibly smaller sparse
instance with positive prices and exact maximum-price marginals.
Deletion preserves the literal sparse direct-sum hypotheses. -/
theorem sparse_rainbow_critical_extreme_law_of_failure
    (M : SparseRainbowModel E C B) (β : ℝ) (hβ : 0<β)
    (hFail : ∃ x∈commonRankSet M.r, (fun a => x a/β) ∉ Critical.LawHull (commonRankIndependent M.r)) :
    ∃ (G : Type) (d : DecidableEq G) (f : Fintype G),
      letI := d
      letI := f
      ∃ (N : SparseRainbowModel G C B) (x : G→ℝ) (τ : ℝ) (q : G→ℝ) (p : Finset G→ℝ),
        x∈(commonRankSet N.r).extremePoints ℝ ∧ β<τ ∧ (∀ e,0<x e) ∧ (∀ e,0<q e) ∧
        Critical.Law (commonRankIndependent N.r) p ∧
        Critical.objective q x=τ ∧ (∀ e,Critical.marginal p e=x e/τ) ∧
        (∀ m,commonRankIndependent N.r m → Critical.matchingScore q m≤1) ∧
        (∀ m,0<p m → Critical.matchingScore q m=1) := by
  classical
  have hN : ∃ n,SparseRainbowFailureAt C B β n :=
    ⟨Fintype.card E,E,‹DecidableEq E›,‹Fintype E›,rfl,M,hFail⟩
  obtain ⟨G,d,f,hG,N,x₀,hX₀,hbad₀⟩ := Nat.find_spec hN
  letI := d
  letI := f
  obtain ⟨x,hExt,hbad⟩ := commonRankSet_extreme_failure N.r N.hr.cardLe β ⟨x₀,hX₀,hbad₀⟩
  have hX := hExt.1
  have hdel (e : G) : (fun i => if i=e then 0 else x i/β) ∈
      Critical.LawHull (commonRankIndependent N.r) := by
    apply commonRank_delete_law N.r β x hX e
    intro y hy
    apply Classical.byContradiction
    intro hFail
    have hCard : Fintype.card {i : G // i ≠ e} < Nat.find hN := by
      rw [← hG]
      exact Fintype.card_subtype_lt (x := e) (fun h => h rfl)
    exact Nat.find_min hN hCard ⟨{i : G // i ≠ e},inferInstance,inferInstance,rfl,N.erase e,y,hy,hFail⟩
  have hEmpty : commonRankIndependent N.r ∅ := by intro c; simpa using N.hr.zero c
  have hSingle (e : G) : commonRankIndependent N.r {e} := by intro c; simpa using N.hr.singleton c e
  obtain ⟨τ,q,p,hτ,hp,hq,hLaw,hVal,hmarg,hb,hSupp⟩ := Critical.normalized_critical_law
    (commonRankIndependent N.r) hEmpty hSingle N.hr.eraseIndependent x hX.1 β hβ hbad hdel
  exact ⟨G,d,f,N,x,τ,q,p,hExt,hτ,hp,hq,hLaw,hVal,hmarg,hb,hSupp⟩

#print axioms sparse_rainbow_critical_extreme_law_of_failure
end
end MatroidBounds
