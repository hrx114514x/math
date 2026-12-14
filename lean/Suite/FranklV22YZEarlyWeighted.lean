import Suite.FranklV22YZForecastReceiver
import Suite.FranklV22YZStoppedVariance
open scoped BigOperators
namespace FranklV22YZEarlyWeighted
open Set Real FranklV10MaskedConstants FranklV23YZStoppedParameters
open FranklV22YZForecastReceiver FranklV22YZStoppedVariance
theorem actual_mask_deficit_upper {J K : Type*} [Fintype J] [Fintype K]
    (a : K→ℝ) (w p : K→J→ℝ) (m : ℝ)
    (ha : ∀ k,0≤a k) (hw : ∀ k i,0≤w k i)
    (hW : ∀ k,∑ i,w k i=1) (hm : ∀ k,∑ i,w k i*p k i=m) :
    m*(1-m) - ∑ k,a k*((∑ i,w k i*(p k i)^2)-m^2) ≤ m*(1-m) := by
  have eq (k : K) :
      (∑ i,w k i*((p k i-m)^2)) = (∑ i,w k i*(p k i)^2)-m^2 := by
    simp_rw [show ∀ i,w k i*(p k i-m)^2=w k i*(p k i)^2-2*m*(w k i*p k i)+m^2*w k i by intro; ring,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hW,hm]
    ring
  apply sub_le_self
  simp_rw [← eq]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hw k i) (sq_nonneg _))))

/-- Entire analytic weight-change bridge to the H early fitted bracket:
the actual copied-cut forecasts supply the stopped lemma's input interval,
and every support-compatible receiving reference is allowed. -/
theorem early_with_actual_copied_variance
    {J K M U : Type*} [Fintype J] [Fintype K] [Fintype M] [Fintype U]
    [Nonempty M]
    (w p ξ : J→ℝ) (v f : J→K→ℝ) (a : M→ℝ) (cw cq : M→U→ℝ)
    (m Δ BR : ℝ) (hm : m ∈ Icc (0.6112:ℝ) 1)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hmean : ∑ i,w i*p i=m) (hp : ∀ i,p i∈Icc 0 1)
    (hξ : ∀ i,ξ i∈Icc 0 1) (hv : ∀ i j,0≤v i j)
    (hV : ∀ i, ∑ j,v i j=1) (hRefine : ∀ i, ∑ j,v i j*f i j=p i)
    (ha : ∀ k,0≤a k) (hA : ∑ k,a k=1)
    (hCW : ∀ k j,0≤cw k j) (hCW1 : ∀ k,∑ j,cw k j=1)
    (hCQ : ∀ k j,cq k j∈Icc 0 1)
    (hMean : ∀ k,∑ j,cw k j*cq k j=m)
    (hEntropy : ∀ k,0.295 ≤ ∑ j,cw k j*bitEntropy (cq k j))
    (hSupport : let d := m*(1-m) - ∑ k,a k*((∑ j,cw k j*(cq k j)^2)-m^2)
      ∀ i j,0<FranklV22YZStoppedTransfer.stoppedActual θ (p i) j →
      0<FranklV22YZStoppedTransfer.stoppedRef θ m d (ξ i) j) :
    let tA := bitEntropy m-(∑ i,w i*bitEntropy (p i))
    let d := m*(1-m) - ∑ k,a k*((∑ j,cw k j*(cq k j)^2)-m^2)
    θ*(Δ+BR+0.000072+0.01746*tA+(∑ i,w i*earlyPhi (p i))) + 0.00054*θ*tA ≤
      θ*(Δ+BR+0.000072)+L*(∑ i,w i*FranklV22YZStoppedTransfer.stoppedKL θ m d (p i) (ξ i))+
      θ*(∑ i,w i*∑ j,v i j*earlyPhi (f i j)) := by
  dsimp only at hSupport ⊢
  let k : M := Classical.choice inferInstance
  have hmU := retained_mean_upper (cw k) (cq k) m (hCW k) (hCW1 k) (hCQ k) (hMean k)
    ⟨by linarith [hm.1],hm.2⟩ (hEntropy k)
  apply early_price_transfer w p ξ v f _ _ Δ BR ⟨hm.1,hmU.le⟩
  · exact stopped_mask_variance_deficit a cw cq m ha hA hCW hCW1 hCQ hMean hEntropy
  · exact actual_mask_deficit_upper a cw cq m ha hCW hCW1 hMean
  all_goals assumption
end FranklV22YZEarlyWeighted
#print axioms FranklV22YZEarlyWeighted.early_with_actual_copied_variance
