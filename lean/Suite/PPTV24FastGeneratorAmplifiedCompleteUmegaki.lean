import Suite.PPTV24FastAmplifiedHasGenerator
import Suite.PPTV24FastResetAmplifiedCompleteUmegaki

namespace LeanSuite.PPTSlot
attribute [local instance] ExactPPTFarMarkov.f ExactPPTFarMarkov.d ExactPPTFarMarkov.nf
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
local notation "Mat" => fun A : Type => Matrix A A ℂ
local notation "J" => PPTChoi.choi
set_option maxHeartbeats 2500000
theorem finite_fast_reset_clock_generator_far_and_completeUmegaki
    (m : ℕ) (hm : 2≤m) (a ε : ℝ) (ap : 0≤a) (ep : 0<ε) (e2 : ε≤2) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ,
      ∃ N : ℕ, 0<N ∧ ∃ H : ExactPPTFarMarkov m ε,
        (∃ ek : H.K=trialTower W.K N, ∀ t : ℝ,
          HEq (H.P t) (probeTensorChannel (W.unitClock t) N)) ∧
        (∃ Gh : Mat H.K→ₗ[ℂ]Mat H.K, HasChoiGenerator H.P Gh ∧ HSSelfAdjoint Gh) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] (t : ℝ), 0≤t →
          ∀ (X : Matrix (R×trialTower W.K N) (R×trialTower W.K N) ℂ) (p : X.PosSemidef),
            X.trace.re=1 → ∀ (q : (amplifiedEndo (probeTensorChannel (W.unitClock t) N) X).PosSemidef),
              let Y := amplifiedEndo (probeTensorChannel (W.unitClock t) N) X
              matchedReferenceProduct Y=matchedReferenceProduct X ∧
              matchedReferenceUmegakiTrace Y q.1 (matched_reference_canonical_psd Y q).1 ≤
                Real.exp (-(a*t))*matchedReferenceUmegakiTrace X p.1 (matched_reference_canonical_psd X p).1 := by
  obtain ⟨γ,gp,W,ag,N,np,H,hlink,generator⟩ := finite_fast_reset_clock_amplified_far_generator m hm a ε ap ep e2
  refine ⟨γ,gp,W,N,np,H,hlink,generator,?_⟩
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

#print axioms finite_fast_reset_clock_generator_far_and_completeUmegaki
end
end LeanSuite.PPTSlot
