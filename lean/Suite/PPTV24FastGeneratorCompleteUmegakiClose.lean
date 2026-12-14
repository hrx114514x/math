import Suite.PPTV24FastThresholdHasGenerator
import Suite.PPTV24MatchedReferenceUmegakiContraction

namespace LeanSuite.PPTSlot
open scoped Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual matched-reference Umegaki entropy for the single-copy original
clock, for every finite reference, with arbitrary decay rate at the
exact PPT threshold. Equality of reference states is part of the result,
including for singular density matrices. -/
theorem finite_fast_reset_generator_Umegaki_and_close (m : ℕ) (hm : 2≤m)
    (a η : ℝ) (ap : 0≤a) (ηp : 0<η) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ,
      (∃ G : Matrix W.K W.K ℂ→ₗ[ℂ]Matrix W.K W.K ℂ,
        HasChoiGenerator W.unitClock G ∧ HSSelfAdjoint G) ∧
      (∃ d : ℝ,d<η ∧ ProjectiveDiamondLE (W.unitClock 1-depolarizeMap) d) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (t : ℝ), 0≤t →
        ∀ (X : Matrix (R×W.K) (R×W.K) ℂ) (xp : X.PosSemidef), X.trace.re=1 →
          ∀ yp : (amplifiedEndo (W.unitClock t) X).PosSemidef,
            let Y := amplifiedEndo (W.unitClock t) X
            matchedReferenceProduct Y=matchedReferenceProduct X ∧
              matchedReferenceUmegakiTrace Y yp.1 (matched_reference_canonical_psd Y yp).1 ≤
              Real.exp (-(a*t))*matchedReferenceUmegakiTrace X xp.1 (matched_reference_canonical_psd X xp).1 := by
  let γ := 2*(max a (Real.log (2/η))+1)
  have ga : 2*a<γ := by dsimp [γ]; linarith [le_max_left a (Real.log (2/η))]
  have gp : 0<γ := by linarith
  have gb : 2*Real.log (2/η)<γ := by dsimp [γ]; linarith [le_max_right a (Real.log (2/η))]
  obtain ⟨W,G,hG,hHS⟩ := finite_fast_reset_exact_threshold_has_generator m hm γ gp
  have cut : γ/2<γ*W.τ := by linarith [mul_lt_mul_of_pos_left W.time_lo gp]
  have w : a<γ*W.τ := by linarith
  have d : 2*Real.exp (-(γ*W.τ))<η := by
    have e : Real.exp (-(γ*W.τ))<Real.exp (-(Real.log (2/η))) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg (Real.log _),Real.exp_log (div_pos (by norm_num) ηp)] at e
    have e' : (2/η)⁻¹=η/2 := by field_simp
    linarith
  refine ⟨γ,gp,W,⟨G,hG,hHS⟩,⟨_,d,W.unitClock_diamond_close⟩,?_⟩
  intro R f d t ht X xp xt yp
  letI := f
  letI := d
  let Y := amplifiedEndo (W.unitClock t) X
  have tp := (W.unitClock_channel gp.le t ht).2.1
  have hYM := amplifiedEndo_marginal (W.unitClock t) tp X
  have hYt : Y.trace.re=1 := by
    change (amplifiedEndo (W.unitClock t) X).trace.re=1
    rw [amplifiedEndo_trace _ tp,xt]
  refine ⟨?_,?_⟩
  · simp only [matchedReferenceProduct,Y,hYM]
  · change matchedReferenceUmegakiTrace Y yp.1 (matched_reference_canonical_psd Y yp).1≤_
    rw [matched_reference_Umegaki_trace_eq_deficit Y yp hYt,
      matched_reference_Umegaki_trace_eq_deficit X xp xt]
    have hle : Real.exp (-(γ*W.τ*t))≤Real.exp (-(a*t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right w.le ht))
    exact (W.complete_reference_deficit gp.le t ht X xp xt yp).trans
      (mul_le_mul_of_nonneg_right hle (referenceEntropyDeficit_nonneg X xp xt))

#print axioms finite_fast_reset_generator_Umegaki_and_close
end
end LeanSuite.PPTSlot
