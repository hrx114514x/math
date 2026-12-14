import Suite.PPTV24SiteClockTowerRate
namespace LeanSuite.PPTSlot
open scoped Matrix ComplexOrder
noncomputable section

theorem FastResetThreshold.probeTensor_completeUmegaki {m : ℕ} {γ : ℝ}
    (W : FastResetThreshold m γ) (γ0 : 0≤γ) (t : ℝ) (ht : 0≤t) (n : ℕ)
    {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    (X : Matrix (R×trialTower W.K n) (R×trialTower W.K n) ℂ) (p : X.PosSemidef)
    (tx : X.trace.re=1)
    (q : (amplifiedEndo (probeTensorChannel (W.unitClock t) n) X).PosSemidef) :
    let Y := amplifiedEndo (probeTensorChannel (W.unitClock t) n) X
    matchedReferenceProduct Y=matchedReferenceProduct X ∧
      matchedReferenceUmegakiTrace Y q.1 (matched_reference_canonical_psd Y q).1 ≤
        Real.exp (-(γ*W.τ*t))*matchedReferenceUmegakiTrace X p.1 (matched_reference_canonical_psd X p).1 := by
  dsimp only
  let s := W.τ*t
  let u := Real.exp (-(γ*s))
  have hs : 0≤s := mul_nonneg (by linarith [W.time_lo]) ht
  have u0 : 0≤u := Real.exp_nonneg _
  have u1 : u≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg γ0 hs))
  let G := probeTensorChannel (W.unitClock t) n
  let Y := amplifiedEndo G X
  have qY : Y.PosSemidef := q
  have gT := probeTensorChannel_tp (W.unitClock t) (W.unitClock_channel γ0 t ht).2.1 n
  have mY := amplifiedEndo_marginal G gT X
  have ty : Y.trace.re=1 := by
    dsimp only [Y]
    rw [amplifiedEndo_trace G gT,tx]
  refine ⟨?_,?_⟩
  · change matchedReferenceProduct Y=matchedReferenceProduct X
    unfold matchedReferenceProduct
    rw [show LeanSuite.GlueV10.marginalL Y=LeanSuite.GlueV10.marginalL X from mY]
  · change matchedReferenceUmegakiTrace Y qY.1 (matched_reference_canonical_psd Y qY).1 ≤
        Real.exp (-(γ*W.τ*t))*matchedReferenceUmegakiTrace X p.1 (matched_reference_canonical_psd X p).1
    rw [matched_reference_Umegaki_trace_eq_deficit Y qY ty,
      matched_reference_Umegaki_trace_eq_deficit X p tx]
    have E : γ*W.τ*t=γ*s := by dsimp [s]; ring
    rw [E]
    exact probeTensorClock_rate_mixDepolarize (W.V s) (W.Vcp s hs)
      (W.Vbalance s).1 (W.Vbalance s).2 u u0 u1 n X p tx q

theorem finite_fast_reset_clock_amplified_far_and_completeUmegaki
    (m : ℕ) (hm : 2≤m) (a ε : ℝ) (ap : 0≤a) (ep : 0<ε) (e2 : ε≤2) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ,
      ∃ N : ℕ, 0<N ∧ ∃ H : ExactPPTFarMarkov m ε,
        (∃ ek : H.K=trialTower W.K N, ∀ t : ℝ,
          HEq (H.P t) (probeTensorChannel (W.unitClock t) N)) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] (t : ℝ), 0≤t →
          ∀ (X : Matrix (R×trialTower W.K N) (R×trialTower W.K N) ℂ) (p : X.PosSemidef),
            X.trace.re=1 → ∀ (q : (amplifiedEndo (probeTensorChannel (W.unitClock t) N) X).PosSemidef),
              let Y := amplifiedEndo (probeTensorChannel (W.unitClock t) N) X
              matchedReferenceProduct Y=matchedReferenceProduct X ∧
              matchedReferenceUmegakiTrace Y q.1 (matched_reference_canonical_psd Y q).1 ≤
                Real.exp (-(a*t))*matchedReferenceUmegakiTrace X p.1 (matched_reference_canonical_psd X p).1 := by
  obtain ⟨γ,gp,W,ag,N,np,H,ek,ekT⟩ := finite_fast_reset_clock_amplified_far m hm a ε ap ep e2
  refine ⟨γ,gp,W,N,np,H,⟨ek,ekT⟩,?_⟩
  intro R f d nn t ht X p tx q
  letI := f
  letI := d
  letI := nn
  obtain ⟨same,rate⟩ := W.probeTensor_completeUmegaki gp.le t ht N X p tx q
  refine ⟨same,rate.trans ?_⟩
  have e : Real.exp (-(γ*W.τ*t))≤Real.exp (-(a*t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ag.le ht))
  apply mul_le_mul_of_nonneg_right e
  rw [matched_reference_Umegaki_trace_eq_deficit _ p tx]
  exact referenceEntropyDeficit_nonneg X p tx

#print axioms FastResetThreshold.probeTensor_completeUmegaki
#print axioms finite_fast_reset_clock_amplified_far_and_completeUmegaki
end
end LeanSuite.PPTSlot
