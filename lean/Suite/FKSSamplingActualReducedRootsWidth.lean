import Suite.FKSSamplingReducedRootsOperationWidth
import Suite.FKSSamplingOracleReducedChargeClosed

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

/-- Width of every actual reduced-update state at the genuine terminal
ordinary plane frame. The target uses the original restricted basic
coordinate grid and rank denominator; no oracle/stability premise. -/
theorem sampling_actual_reduced_roots_operation_width (ed : E→Finset V)
    (x : E→ℝ) (q : E→ℚ) (n D : ℕ) (hn : 2≤n) (hD : 0<D) (hE : Fintype.card E≤n)
    (hRank : ∀ e,2≤(ed e).card∧(ed e).card≤n)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hp : ∀ e,0<x e)
    (hq : ∀ e,(q e:ℝ)=x e) (hP : ¬∃ S,EligibleSamplingPlane ed x n S)
    (hGrid : ∀ e,denominatorGrid D (q e)) (e₀ : E) :
    let N := samplingExplicitFuel n
    let B := samplingExplicitBitCap n
    let γ := samplingGammaRat n
    let a := samplingKappaRat n/(n:ℚ)
    let G := 2^(B*N)*(D*samplingAllRankDen n*γ.den)
    let y (e : E) := rationalDiscount (ed e).card*q e
    let L₀ : List (SamplingAtom E) := [(1,∅)]
    ∀ T∈samplingReducedLawRoots ed y n B e₀ N L₀,
      let δ := samplingDeficitMaximum y T γ e₀
      let h (e : E) := samplingDeficitRat y T γ e/δ
      (∀ p∈T,denominatorGrid G p.1) ∧
      (∀ q∈(samplingHalvingsCharged (a*δ) B).2.2,denominatorGrid (a.den*G) q∧0≤q∧q≤2) ∧
      (¬δ≤γ/2 →
      ∃ P : ℕ,0<P∧P≤2*G ∧
        (∀ e,0≤h e∧h e≤1∧denominatorGrid P (h e)) ∧
        (∀ τ∈samplingRatThresholds h,denominatorGrid P τ∧0≤τ∧τ≤(Fintype.card E+1:ℕ)) ∧
        (∀ m : Finset E,(samplingRatPrice h m).den≤P ∧
          0≤(samplingRatPrice h m).num ∧ (samplingRatPrice h m).num≤(m.card*P:ℕ)) ∧
        ∀ q∈(samplingSortedClipCharged y T).amounts,denominatorGrid G q∧0≤q∧q≤1) := by
  classical
  intro N B γ a G y L₀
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

  have hYG (e : E) : denominatorGrid (D*samplingAllRankDen n) (y e) :=
    sampling_discount_target_grid (ed e).card n D (q e) (hne e).card_pos (hRank e).2 (hGrid e)
  have hL0 : SamplingListProbability ed L₀ := by
    constructor
    · intro a ha
      have H : a=(1,∅) := List.mem_singleton.mp ha
      subst a
      refine ⟨by norm_num,?_⟩
      intro i hi
      exact (Finset.not_mem_empty i hi).elim
    · norm_num [L₀,samplingListMass,total]
  have hDy (a : SamplingAtom E) (ha : a∈L₀) : dyadic 0 a.1 := by
    have H : a=(1,∅) := List.mem_singleton.mp ha
    rw [H]
    exact ⟨1,by norm_num⟩
  simpa only [zero_add] using sampling_reduced_roots_operation_width ed x y L₀ n B N 0
    (D*samplingAllRankDen n) hn e₀ hE hY hy hL0 hRed hne
    (sampling_explicit_bit_cap_correct n hn) hStable hDy
    (Nat.mul_pos hD (sampling_all_rank_den_bound n).1) hYG

#print axioms sampling_actual_reduced_roots_operation_width
end FKS
