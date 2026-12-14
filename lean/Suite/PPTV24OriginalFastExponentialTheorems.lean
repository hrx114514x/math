import Suite.PPTV24ClockGeneratorExponential
import Suite.PPTV24FastGeneratorCompleteUmegakiClose

namespace LeanSuite.PPTSlot
attribute [local instance] ExactPPTFarMarkov.f ExactPPTFarMarkov.d ExactPPTFarMarkov.nf
open scoped Matrix ComplexOrder
noncomputable section
local notation "Mat" => fun A : Type => Matrix A A ℂ
theorem finite_fast_reset_exponential_Umegaki_and_close (m : ℕ) (hm : 2≤m)
    (a η : ℝ) (ap : 0≤a) (ηp : 0<η) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ,
      (∃ G : Matrix W.K W.K ℂ→ₗ[ℂ]Matrix W.K W.K ℂ,
        HasChoiGenerator W.unitClock G ∧ HSSelfAdjoint G ∧ W.unitClock=expGenerator G) ∧
      (∃ d : ℝ,d<η ∧ ProjectiveDiamondLE (W.unitClock 1-depolarizeMap) d) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (t : ℝ), 0≤t →
        ∀ (X : Matrix (R×W.K) (R×W.K) ℂ) (xp : X.PosSemidef), X.trace.re=1 →
          ∀ yp : (amplifiedEndo (W.unitClock t) X).PosSemidef,
            let Y := amplifiedEndo (W.unitClock t) X
            matchedReferenceProduct Y=matchedReferenceProduct X ∧
              matchedReferenceUmegakiTrace Y yp.1 (matched_reference_canonical_psd Y yp).1 ≤
              Real.exp (-(a*t))*matchedReferenceUmegakiTrace X xp.1 (matched_reference_canonical_psd X xp).1 := by
  obtain ⟨γ,hγ,W,⟨G,D,A⟩,C,R⟩ := finite_fast_reset_generator_Umegaki_and_close m hm a η ap ηp
  exact ⟨γ,hγ,W,⟨G,D,A,W.clock_eq_expGenerator G D⟩,C,R⟩

theorem finite_fast_reset_exponential_clock_far_and_completeUmegaki
    (m : ℕ) (hm : 2≤m) (a ε : ℝ) (ap : 0≤a) (ep : 0<ε) (e2 : ε≤2) :
    ∃ γ : ℝ, 0<γ ∧ ∃ W : FastResetThreshold m γ,
      ∃ N : ℕ, 0<N ∧ ∃ H : ExactPPTFarMarkov m ε,
        (∃ ek : H.K=trialTower W.K N, ∀ t : ℝ,
          HEq (H.P t) (probeTensorChannel (W.unitClock t) N)) ∧
        (∃ Gh : Mat H.K→ₗ[ℂ]Mat H.K, HasChoiGenerator H.P Gh ∧ HSSelfAdjoint Gh ∧ H.P=expGenerator Gh) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R] [Nonempty R] (t : ℝ), 0≤t →
          ∀ (X : Matrix (R×trialTower W.K N) (R×trialTower W.K N) ℂ) (p : X.PosSemidef),
            X.trace.re=1 → ∀ (q : (amplifiedEndo (probeTensorChannel (W.unitClock t) N) X).PosSemidef),
              let Y := amplifiedEndo (probeTensorChannel (W.unitClock t) N) X
              matchedReferenceProduct Y=matchedReferenceProduct X ∧
              matchedReferenceUmegakiTrace Y q.1 (matched_reference_canonical_psd Y q).1 ≤
                Real.exp (-(a*t))*matchedReferenceUmegakiTrace X p.1 (matched_reference_canonical_psd X p).1 := by
  obtain ⟨γ,hγ,W,N,hN,H,Hlink,⟨G,D,A⟩,R⟩ :=
    finite_fast_reset_clock_generator_far_and_completeUmegaki m hm a ε ap ep e2
  exact ⟨γ,hγ,W,N,hN,H,Hlink,⟨G,D,A,H.clock_eq_expGenerator G D⟩,R⟩

#print axioms finite_fast_reset_exponential_Umegaki_and_close
#print axioms finite_fast_reset_exponential_clock_far_and_completeUmegaki
end
end LeanSuite.PPTSlot
