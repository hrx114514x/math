import Suite.PPTV24MatchedReferenceUmegakiContraction

namespace LeanSuite.PPTSlot
open scoped Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual matched-reference Umegaki entropy for the single-copy original
clock, for every finite reference, with arbitrary decay rate at the
exact PPT threshold. Equality of reference states is part of the result,
including for singular density matrices. -/
theorem finite_fast_reset_complete_Umegaki_and_close (m : ℕ) (hm : 2≤m)
    (a η : ℝ) (ap : 0≤a) (ηp : 0<η) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ,
      (∃ d : ℝ,d<η ∧ ProjectiveDiamondLE (W.unitClock 1-depolarizeMap) d) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (t : ℝ), 0≤t →
        ∀ (X : Matrix (R×W.K) (R×W.K) ℂ) (xp : X.PosSemidef), X.trace.re=1 →
          ∀ yp : (amplifiedEndo (W.unitClock t) X).PosSemidef,
            let Y := amplifiedEndo (W.unitClock t) X
            matchedReferenceProduct Y=matchedReferenceProduct X ∧
              matchedReferenceUmegakiTrace Y yp.1 (matched_reference_canonical_psd Y yp).1 ≤
              Real.exp (-(a*t))*matchedReferenceUmegakiTrace X xp.1 (matched_reference_canonical_psd X xp).1 := by
  obtain ⟨γ,gp,W,close,H⟩:=finite_fast_reset_complete_deficit_and_close m hm a η ap ηp
  refine ⟨γ,gp,W,close,?_⟩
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
    exact H R t ht X xp xt yp

#print axioms finite_fast_reset_complete_Umegaki_and_close
end
end LeanSuite.PPTSlot
