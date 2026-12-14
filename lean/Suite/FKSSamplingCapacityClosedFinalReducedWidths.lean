import Suite.FKSSamplingCapacityFinalReducedWidths
import Suite.FKSSamplingActualReducedRootsWidth

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_closed_final_reduced_thinning_width (ed : E→Finset V)
    (x : E→ℝ) (q : E→ℚ) (n D : ℕ) (hn : 2≤n) (hD : 0<D) (hE : Fintype.card E≤n)
    (hRank : ∀ e,2≤(ed e).card∧(ed e).card≤n)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hp : ∀ e,0<x e)
    (hq : ∀ e,(q e:ℝ)=x e) (hP : ¬∃ S,EligibleSamplingPlane ed x n S)
    (hGrid : ∀ e,denominatorGrid D (q e)) (e₀ : E) :
    let N := samplingExplicitFuel n
    let B := samplingExplicitBitCap n
    let y (e : E) := rationalDiscount (ed e).card*q e
    let L₀ : List (SamplingAtom E) := [(1,∅)]
    let steps := samplingDeterministicRun ed y n B e₀ N L₀
    let R := seriesLaw L₀ steps
    let seq := (Finset.univ : Finset E).sort (·≤·)
    (samplingThinManyCharged y seq R).value=samplingDeterministicReducedOutput ed y n B N e₀ ∧
    ∀ z∈(samplingThinManyCharged y seq R).amounts,
      denominatorGrid (2^(B*N)*(D*samplingAllRankDen n)) z ∧ 0≤z∧z≤1 := by
  classical
  intro N B y L₀ steps R seq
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
  have hYG (e : E) : denominatorGrid (D*samplingAllRankDen n) (y e) :=
    sampling_discount_target_grid (ed e).card n D (q e) (hne e).card_pos (hRank e).2 (hGrid e)
  obtain ⟨_,_,_,hFuel⟩ := sampling_explicit_fuel_polynomial
  exact sampling_actual_final_reduced_thinning_width ed x y n N B hn e₀ v₀ hE hY hy hRed hne
    hx hp hI (fun e=>(hRank e).1) (sampling_explicit_bit_cap_correct n hn)
    (hFuel n hn).2 (D*samplingAllRankDen n) hYG
#print axioms sampling_closed_final_reduced_thinning_width
end FKS
