import Suite.FKSSamplingOracleRunCharge
import Suite.FKSSamplingOracleUpdateWidth
import Suite.FKSSamplingDeterministicFixedGrid

namespace FKS
open LeanSuite.SamplingThinning
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
set_option linter.unusedSectionVars false

/-- Actual laws passed to or returned by a deterministic reduced update
before the one final exact thinning. -/
def samplingReducedLawRoots (ed : E→Finset V) (y : E→ℚ) (n B : ℕ) (e₀ : E) :
    ℕ→List (SamplingAtom E)→List (List (SamplingAtom E))
  | 0,L => [L]
  | N+1,L => L::(match samplingDeterministicUpdate ed y L n B e₀ with
    | none => []
    | some (m,i) => samplingReducedLawRoots ed y n B e₀ N (mixLaw m ((1/2:ℚ)^i) L))

theorem sampling_reduced_law_roots_grid (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (L : List (SamplingAtom E)) (n B N k : ℕ) (hn : 2≤n) (e₀ : E)
    (hnE : Fintype.card E≤n) (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i∧y i≤1)
    (hL : SamplingListProbability ed L) (hRed : HasReducedSamplingGap ed x n)
    (hne : ∀ e,(ed e).Nonempty)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hStable : ∀ L, SamplingListProbability ed L→∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n)
    (hGrid : ∀ a∈L,dyadic k a.1) :
    ∀ T∈samplingReducedLawRoots ed y n B e₀ N L,
      SamplingListProbability ed T ∧ ∀ a∈T,denominatorGrid (2^(k+B*N)) a.1 := by
  induction N generalizing L k with
  | zero =>
    intro T hT
    have HT : T=L := by simpa [samplingReducedLawRoots] using hT
    subst T
    exact ⟨hL,fun a ha=>by simpa using denominatorGrid_dyadic (hGrid a ha)⟩
  | succ N ih =>
    intro T hT
    have hStep := sampling_deterministic_update_correct ed x y L n B hn e₀ hnE hY hy hL hRed hne
      hExp (hStable L hL)
    have hFirst : ∀ a∈L,denominatorGrid (2^(k+B*(N+1))) a.1 :=
      fun a ha=>denominatorGrid_multiple (pow_dvd_pow 2 (by omega)) (denominatorGrid_dyadic (hGrid a ha))
    cases h : samplingDeterministicUpdate ed y L n B e₀ with
    | none =>
      have HT : T=L := by simpa [samplingReducedLawRoots,h] using hT
      subst T
      exact ⟨hL,hFirst⟩
    | some p =>
      rcases p with ⟨m,i⟩
      rw [h] at hStep
      obtain ⟨hi,hNext⟩ := hStep
      let R := mixLaw m ((1/2:ℚ)^i) L
      have hTG : T=L ∨ T∈samplingReducedLawRoots ed y n B e₀ N R := by
        simpa only [samplingReducedLawRoots,h,List.mem_cons] using hT
      rcases hTG with rfl|hTG
      · exact ⟨hL,hFirst⟩
      have hD : ∀ a∈R,dyadic (k+i) a.1 := mixLaw_dyadic m k i L hGrid
      have hIH := ih R (k+i) hNext.probability hD T hTG
      refine ⟨hIH.1,fun a ha=>denominatorGrid_multiple (pow_dvd_pow 2 ?_) (hIH.2 a ha)⟩
      rw [Nat.mul_succ]
      omega

#print axioms sampling_reduced_law_roots_grid
end FKS
