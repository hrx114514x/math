import Suite.MatroidV10MinimalCritical
import Suite.MatroidV10RankRealizer

namespace MatroidBounds
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E]

def independentFamily (r : C → Finset E → ℕ) (c : C) : Finset (Finset E) :=
  Finset.univ.filter (fun S => r c S = S.card)

def rankFamilySize (r : C → Finset E → ℕ) : ℕ :=
  ∑ c : C, (independentFamily r c).card

theorem commonLawHull_mono (r R : C → Finset E → ℕ)
    (h : ∀ c S, R c S = S.card → r c S = S.card) :
    Critical.LawHull (commonRankIndependent R) ⊆
      Critical.LawHull (commonRankIndependent r) := by
  rintro x ⟨p,hp,hx⟩
  exact ⟨p,⟨hp.1,hp.2.1,fun m hm c => h c m (hp.2.2 m hm c)⟩,hx⟩

/-- When color-independent families only shrink, keeping their total
    finite size forces every rank function to stay exactly the same. -/
theorem rankRefinement_eq_of_size
    (r R : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (hR : FiniteRankAxioms R)
    (h : ∀ c S, R c S = S.card → r c S = S.card)
    (hSize : rankFamilySize r ≤ rankFamilySize R) :
    R = r := by
  classical
  funext c
  apply rank_eq_of_same_independence _ _ (hR.zero c) (hr.zero c) (hR.mono c) (hr.mono c)
    (hR.submod c) (hr.submod c) (hR.step c) (hr.step c)
  have hSub (c : C) : independentFamily R c ⊆ independentFamily r c := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h c S (Finset.mem_filter.mp hS).2⟩
  have hEq : independentFamily R c = independentFamily r c := by
    apply Finset.eq_of_subset_of_card_le (hSub c)
    apply le_of_not_gt
    intro hLt
    have hh : rankFamilySize R < rankFamilySize r :=
      Finset.sum_lt_sum (fun a _ => Finset.card_le_card (hSub a))
        ⟨c,Finset.mem_univ _,hLt⟩
    exact (not_lt_of_ge hSize) hh
  intro S
  have hEq' : S ∈ independentFamily R c ↔ S ∈ independentFamily r c := by rw [hEq]
  simpa [independentFamily] using hEq'

/-- Second minimization in the original proof, on a fixed ground set:
    choose a failing instance with the fewest independent sets in sum.
    No stricter rank replacement preserving the chosen failed vector is
    possible, and the conclusion is equality of the rank functions. -/
theorem refinement_minimal_failure [Nonempty C]
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (β : ℝ)
    (hFail : ∃ x ∈ commonRankSet r, (fun e => x e/β) ∉ Critical.LawHull (commonRankIndependent r)) :
    ∃ (R : C → Finset E → ℕ) (x : E → ℝ),
      FiniteRankAxioms R ∧ x ∈ (commonRankSet R).extremePoints ℝ ∧
      (fun e => x e/β) ∉ Critical.LawHull (commonRankIndependent R) ∧
      ∀ T : C → Finset E → ℕ, FiniteRankAxioms T → x ∈ commonRankSet T →
        (∀ c S, T c S = S.card → R c S = S.card) → T = R := by
  classical
  let P (n : ℕ) := ∃ R : C → Finset E → ℕ, rankFamilySize R = n ∧
    FiniteRankAxioms R ∧ ∃ x ∈ commonRankSet R, (fun e => x e/β) ∉ Critical.LawHull (commonRankIndependent R)
  have hN : ∃ n, P n := ⟨rankFamilySize r,r,rfl,hr,hFail⟩
  obtain ⟨R,hRn,hR,hRfail⟩ := Nat.find_spec hN
  obtain ⟨x,hx,hxOut⟩ := commonRankSet_extreme_failure R hR.cardLe β hRfail
  refine ⟨R,x,hR,hx,hxOut,?_⟩
  intro T hT hxT hContain
  have hTfail : (fun e => x e/β) ∉ Critical.LawHull (commonRankIndependent T) :=
    fun hc => hxOut (commonLawHull_mono R T hContain hc)
  have hn : Nat.find hN ≤ rankFamilySize T :=
    Nat.find_min' hN ⟨T,rfl,hT,x,hxT,hTfail⟩
  exact rankRefinement_eq_of_size R T hR hT hContain (hRn ▸ hn)

#print axioms refinement_minimal_failure
end
end MatroidBounds
