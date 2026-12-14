import Suite.FKSSamplingOracleReducedOutputCharge
import Suite.FKSSamplingExecBasicProof

namespace FKS
open LeanSuite.SamplingThinning
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Closed budget at the actual no-eligible-plane branch of the ordinary
basic sampler. The true ordinary stability theorem supplies the oracle
progress premise, and the exact executable polynomial fuel/halving
parameters are used. -/
theorem sampling_actual_reduced_charged_budget_no_plane (ed : E→Finset V)
    (x : E→ℝ) (q : E→ℚ) (n : ℕ) (hn : 2≤n) (hE : Fintype.card E≤n)
    (hRank : ∀ e,2≤(ed e).card∧(ed e).card≤n)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hp : ∀ e,0<x e)
    (hq : ∀ e,(q e:ℝ)=x e) (hP : ¬∃ S,EligibleSamplingPlane ed x n S)
    (e₀ : E) :
    let m := Fintype.card E
    let N := samplingExplicitFuel n
    let B := samplingExplicitBitCap n
    let y (e : E) := rationalDiscount (ed e).card*q e
    let R := samplingDeterministicReducedOutputCharged ed y n B N e₀
    R.law=samplingDeterministicReducedOutput ed y n B N e₀ ∧
      R.ratOps≤N*(samplingReducedUpdateRatBudget m (1+N) B+(2*(N+1)+B+1))+
        N*(2*(N+1)+B+1)+m*(3*(1+N+m)+1) ∧
      R.conflictChecks≤N*samplingReducedUpdateConflictBudget m (1+N) := by
  classical
  intro m N B y R
  have hne (e : E) : (ed e).Nonempty :=
    Finset.card_pos.mp ((by decide : 0<2).trans_le (hRank e).1)
  let v₀ := (hne e₀).choose
  have hI := positive_basic_no_parallel ed x hx hp
  have hRed := no_eligible_plane_gives_reduced_gap ed x n hn hRank hI hx.1 hP
  have hY (e : E) : (y e:ℝ)=edgeMass ed x e := by
    unfold y edgeMass
    rw [Rat.cast_mul,rationalDiscount_cast,hq]
  have hy (e : E) : 0≤y e∧y e≤1 := by
    have hD0 : 0≤discount (ed e).card := sampling_discount_nonneg (hne e).card_pos
    have hD1 : discount (ed e).card≤1 :=
      (sampling_discount_le (by decide) (hne e).card_pos).trans (by norm_num [discount,rankFactor])
    have hX : x e≤1 := feasible_coordinate_le_one ed hne x hx.1 e
    have h0 : (0:ℝ)≤(y e:ℝ) := by rw [hY]; exact mul_nonneg hD0 (hx.1.1 e)
    have h1 : (y e:ℝ)≤1 := by
      rw [hY]
      exact (mul_le_of_le_one_left (hx.1.1 e) hD1).trans hX
    exact ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
  have hStable (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
      (h : E→ℝ) (hh : ∀ e,0≤h e) :
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n := by
    let W := samplingSortedClip y L
    obtain ⟨hV,hMass,hM,_⟩ := sampling_sorted_clip_properties ed L y hL.1 hL.2 (fun e=>(hy e).1)
    have hP' := actual_sampling_list_is_law ed W hV hMass
    apply ordinary_sampling_stability_closed ed h x (actualSamplingListLaw W) n v₀
      hP' (by omega) hE hx hp hI (fun e=>(hRank e).1) hx.1 _ hh hne
    intro e
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal e (samplingSortedClip y L):ℝ)≤_
    rw [hM,Rat.cast_min,hY]
    exact min_le_left _ _
  exact ⟨sampling_deterministic_reduced_output_charged_result ed y n B N e₀,
    sampling_deterministic_reduced_output_charged_budget ed x y n B N hn e₀ hE hY hy
      hRed hne (sampling_explicit_bit_cap_correct n hn) hStable⟩

#print axioms sampling_actual_reduced_charged_budget_no_plane
end FKS
