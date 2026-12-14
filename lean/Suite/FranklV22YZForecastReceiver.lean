import Suite.FranklV23YZStoppedFull
import Suite.FranklV22YZHighTransfer
import Suite.FranklV10MaskedBase
import Suite.FranklV10MaskedKLSum
import Suite.FranklV22ShiftAnalyticTableR
namespace FranklV22YZForecastReceiver
open Real Finset Set FranklV10MaskedKLDefect FranklV10MaskedConstants
open FranklV10MaskedKLSum FranklV22ShiftRatEntropy FranklV22ShiftAnalyticTableR

/-- Exact late receiving chain in YZ Appendix B.5, (B.18), on each
public count-history cell. The receiving reference need not be the input law. -/
theorem actual_receiver_split {J : Type*} [Fintype J] (w p : J→ℝ) (s q : ℝ)
    (hn : ∑ i,w i=1) (hm : ∑ i,w i*p i=s) :
    (∑ i,w i*bernKL q (p i)) =
      (∑ i,w i*bernKL s (p i)) + bernKL q s := by
  have he (i : J) : w i*bernKL q (p i)=-(w i*bitEntropy (p i))
      -(w i*p i)*log q-(w i-w i*p i)*log (1-q) := by unfold bernKL; ring
  simp_rw [he,sum_sub_distrib,sum_neg_distrib,← sum_mul]
  rw [sum_sub_distrib,hn,hm,mean_kl_entropy_gap _ _ _ hn hm]
  unfold bernKL
  ring

noncomputable def earlyPhi (x : ℝ) := (1/2)*max 0 (0.09-x)
theorem early_hinge_jensen {J : Type*} [Fintype J] (w p : J→ℝ) (s : ℝ)
    (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1) (hm : ∑ i,w i*p i=s) :
    earlyPhi s ≤ ∑ i,w i*earlyPhi (p i) := by
  unfold earlyPhi
  simp_rw [← mul_assoc, mul_comm (w _) (1/2:ℝ), mul_assoc]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le
  · exact sum_nonneg (fun i _ => mul_nonneg (hw i) (le_max_left _ _))
  · let T := fun i => w i*(0.09-p i)
    have H : ∑ i,T i = 0.09-s := by
      unfold T
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hn, hm, one_mul]
    rw [← H]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i))

private theorem early_split_rat :
    valid (0.8524:ℚ) ∧ (0.30:ℚ) < 0.6112 * Hlo 0.8524 / 0.8524 := by decide +kernel
theorem early_split_endpoint : (0.30:ℝ) <
    0.6112 * FranklV22ShiftEntropyConcave.h 0.8524 / 0.8524 := by
  obtain ⟨hv,hh⟩ := early_split_rat
  have h := (bounded_h (0.8524:ℚ) hv).1
  have h' : ((0.30:ℚ):ℝ) < ((0.6112 * Hlo 0.8524 / 0.8524 : ℚ):ℝ) := Rat.cast_lt.mpr hh
  push_cast at h h'
  exact h'.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by norm_num))
open FranklV23YZStoppedParameters
theorem early_low_fit_floor (q m : ℝ) (hq : 0 < q) (hq' : q ≤ 0.8524) (hm : 0.6112 ≤ m) :
    0.30 < m * FranklV22ShiftEntropyConcave.h q / q := by
  have h := FranklV22YZHighTransfer.ratio_anti hq hq' (by norm_num : (0.8524:ℝ) ≤ 1)
  rw [← FranklV22ShiftLateScalar.h_eq_bin] at h
  have hx : 0 ≤ FranklV22ShiftEntropyConcave.h 0.8524/0.8524 := by
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<0.6112) hn
    linarith [early_split_endpoint, show (0.6112:ℝ)*(FranklV22ShiftEntropyConcave.h 0.8524/0.8524) =
      0.6112*FranklV22ShiftEntropyConcave.h 0.8524/0.8524 by ring]
  have H : 0.6112 * (FranklV22ShiftEntropyConcave.h 0.8524/0.8524) ≤ m*(FranklV22ShiftEntropyConcave.h q/q) :=
    mul_le_mul hm h hx (by linarith)
  linarith [early_split_endpoint, show (0.6112:ℝ)*(FranklV22ShiftEntropyConcave.h 0.8524/0.8524) =
      0.6112*FranklV22ShiftEntropyConcave.h 0.8524/0.8524 by ring,
      show m*(FranklV22ShiftEntropyConcave.h q/q)=m*FranklV22ShiftEntropyConcave.h q/q by ring]

/-- Actual Proposition 8.14: the weighted recorded-refinement hinge and
the proved changed-reference stopped KL both contribute, keeping the
strict excess allocation 0.00054 times the early entropy gap. -/
theorem early_price_transfer {J K : Type*} [Fintype J] [Fintype K]
    (w p ξ : J→ℝ) (v f : J→K→ℝ) (m d Δ BR : ℝ)
    (hm : m ∈ Set.Icc (0.6112:ℝ) 0.91324)
    (hd₀ : (0.08676:ℝ)*(1-0.08676) ≤ d) (hd₁ : d ≤ m*(1-m))
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hmean : ∑ i,w i*p i=m) (hp : ∀ i,p i∈Set.Icc 0 1)
    (hξ : ∀ i,ξ i∈Set.Icc 0 1) (hv : ∀ i j,0≤v i j)
    (hV : ∀ i, ∑ j,v i j=1)
    (hRefine : ∀ i, ∑ j,v i j*f i j=p i)
    (hSupport : ∀ i j,0<FranklV22YZStoppedTransfer.stoppedActual θ (p i) j →
      0<FranklV22YZStoppedTransfer.stoppedRef θ m d (ξ i) j) :
    let tA := bitEntropy m-(∑ i,w i*bitEntropy (p i))
    θ*(Δ+BR+0.000072+0.01746*tA+(∑ i,w i*earlyPhi (p i))) + 0.00054*θ*tA ≤
      θ*(Δ+BR+0.000072)+L*(∑ i,w i*FranklV22YZStoppedTransfer.stoppedKL θ m d (p i) (ξ i))+
      θ*(∑ i,w i*∑ j,v i j*earlyPhi (f i j)) := by
  dsimp only
  have hD := FranklV23YZStoppedFull.YZ813_averaged w p ξ m d hm hd₀ hd₁ hw hw1 hmean hp hξ hSupport
  have hϕ : (∑ i,w i*earlyPhi (p i)) ≤ ∑ i,w i*∑ j,v i j*earlyPhi (f i j) :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (early_hinge_jensen (v i) (f i) (p i) (hv i) (hV i) (hRefine i)) (hw i))
  have hθ : 0 ≤ θ := le_trans (by norm_num) official_constants.1.le
  have h := mul_le_mul_of_nonneg_left hϕ hθ
  linarith only [hD,h]
end FranklV22YZForecastReceiver
#print axioms FranklV22YZForecastReceiver.actual_receiver_split
#print axioms FranklV22YZForecastReceiver.early_hinge_jensen
#print axioms FranklV22YZForecastReceiver.early_split_endpoint
#print axioms FranklV22YZForecastReceiver.early_price_transfer
