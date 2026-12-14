import Suite.MatroidV10RefinementMinimal

namespace MatroidBounds
open Set
noncomputable section
set_option maxHeartbeats 0

/-- Joint ground-size and independent-family minimality, with a genuine
    exact positive law constructed *after* choosing the refined ranks. -/
theorem lexicographic_critical_law_of_failure {E C : Type}
    [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C]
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
        (∀ m, 0 < p m → Critical.matchingScore q m = 1) ∧
        (∀ T : C → Finset G → ℕ, FiniteRankAxioms T → x ∈ commonRankSet T →
          (∀ c S, T c S = S.card → R c S = S.card) → T = R) := by
  classical
  have hN : ∃ n, RankFailureAt C β n :=
    ⟨Fintype.card E,E,‹DecidableEq E›,‹Fintype E›,rfl,r,hr,hf⟩
  obtain ⟨G,d,f,hG,R₀,hR₀,hn⟩ := Nat.find_spec hN
  letI := d
  letI := f
  obtain ⟨R,x,hR,hx,hbad,hTight⟩ := refinement_minimal_failure R₀ hR₀ β hn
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
  exact ⟨G,d,f,R,x,τ,q,p,hR,hx,hτ,hp,hq,hLaw,hVal,hmarg,hb,hSupp,hTight⟩

#print axioms lexicographic_critical_law_of_failure
end
end MatroidBounds
