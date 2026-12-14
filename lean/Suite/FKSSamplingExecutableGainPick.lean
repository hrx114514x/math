import Suite.FKSSamplingDeterministicPick
import Suite.FKSSamplingActualRationalOracle

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

section
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [LinearOrder E]

/-- A fixed order on input labels makes clipping directly executable.
The order used by thinning need not be part of the analytic setup. -/
def samplingSortedClip (y : E→ℚ) (L : List (SamplingAtom E)) : List (SamplingAtom E) :=
  LeanSuite.SamplingThinning.thinMany (fun e=>min (y e) (listSampleMarginal e L))
    ((Finset.univ : Finset E).sort (·≤·)) L

theorem sampling_sorted_clip_properties (ed : E→Finset V) (L : List (SamplingAtom E)) (y : E→ℚ)
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L) (h1 : samplingListMass L=1)
    (hy : ∀ e,0≤y e) :
    let R := samplingSortedClip y L
    LeanSuite.SamplingThinning.admissible (Matching ed) R ∧ samplingListMass R=1 ∧
      (∀ e,listSampleMarginal e R=min (y e) (listSampleMarginal e L)) ∧
      R.length≤L.length+Fintype.card E := by
  intro R
  let seq := (Finset.univ : Finset E).sort (·≤·)
  have H := LeanSuite.SamplingThinning.thinMany_exact
    (fun e=>min (y e) (listSampleMarginal e L)) (Matching ed) (sampling_matching_erase ed)
    seq L hL (fun e _=>
      ⟨le_min (hy e) (actual_sampling_list_marginal_between_zero_one ed L hL h1 e).1,min_le_right _ _⟩)
  refine ⟨H.1,H.2.1.trans h1,?_,?_⟩
  · intro e
    simpa only [seq,Finset.mem_sort,Finset.mem_univ,if_true] using H.2.2.1 e
  · simpa only [seq,Finset.length_sort,Finset.card_univ] using H.2.2.2

/-- The actual output of the computable maximum-price selector
satisfies the manuscript's price improvement. No oracle choice
over the full matching universe is implemented. -/
theorem sampling_executable_pick_progress (ed : E→Finset V) (h : E→ℚ) (x : E→ℝ)
    (L : List (SamplingAtom E)) (n : ℕ) (hn : 2≤n) (hnE : Fintype.card E≤n)
    (hL : LeanSuite.SamplingThinning.admissible (Matching ed) L) (h1 : samplingListMass L=1)
    (hh : ∀ e,0≤h e) (hh1 : ∀ e,h e≤1) (hne : ∀ e,(ed e).Nonempty)
    (g : E) (hg : h g=1) (hMarg : ∀ e,marginal (actualSamplingListLaw L) e≤edgeMass ed x e)
    (hRed : HasReducedSamplingGap ed x n)
    (hStable : ActualSamplingStableComparison ed (fun e=>(h e:ℝ)) (actualSamplingListLaw L) n) :
    let S := samplingExecutableOracleMoves ed h L
    ∃ H : S.Nonempty, let M := samplingPickBest h S H
      Matching ed M ∧
        (∑ e,(h e:ℝ)*marginal (actualSamplingListLaw L) e)+samplingLambda n <
          (samplingRatPrice h M:ℝ) := by
  classical
  intro S
  let f (e : E) : ℝ := h e
  let P := actualSamplingListLaw L
  have hP := actual_sampling_list_is_law ed L hL h1
  have hExact : S=samplingMoveEnumeration ed f P :=
    sampling_executable_oracle_moves_exact ed h L (fun a ha=>(hL a ha).1)
  have hR (m : Finset E) (_ : 0<P m) : m.card≤n := (Finset.card_le_univ _).trans hnE
  have hF0 (e : E) : 0≤f e := by change (0:ℝ)≤(h e:ℝ); exact_mod_cast hh e
  have hF1 (e : E) : f e≤1 := by change (h e:ℝ)≤1; exact_mod_cast hh1 e
  have hG : f g=1 := by change (h g:ℝ)=1; exact_mod_cast hg
  obtain ⟨m,hm,_,hGain⟩ := actual_sampling_enumerated_progress ed f x P n hn hP hR hF0 hF1
    hne g hG hMarg hRed hStable
  have hmS : m∈S := hExact.symm ▸ hm
  have hS : S.Nonempty := ⟨m,hmS⟩
  let M := samplingPickBest h S hS
  have hMax := sampling_pick_best_correct h S hS
  have hGood : M∈samplingMoveEnumeration ed f P := hExact ▸ hMax.1
  refine ⟨hS,actual_sampling_move_matching ed f P hP M ((mem_samplingMoveEnumeration ed f P hF0 M).mp hGood),?_⟩
  have hBetter : (samplingRatPrice h m:ℝ)≤(samplingRatPrice h M:ℝ) :=
    by exact_mod_cast hMax.2 m hmS
  rw [sampling_rat_price_cast] at hBetter
  exact hGain.trans_le hBetter
end

#print axioms sampling_sorted_clip_properties
#print axioms sampling_executable_pick_progress
end FKS
