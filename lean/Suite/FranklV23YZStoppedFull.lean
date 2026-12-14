import Suite.FranklV23YZStoppedComparison
import Suite.FranklV23YZStoppedParameters
import Suite.FranklV23YZStoppedEndpoints
namespace FranklV23YZStoppedFull
open scoped BigOperators
open Real Set FranklV10MaskedKLDefect FranklV10MaskedConstants
open FranklV23YZStoppedInterior
open FranklV23YZStoppedComparison
open FranklV23YZStoppedMinimizer hiding fit
open FranklV23YZStoppedParameters
private theorem bern_eq_terms (r θ k : ℝ) (hr : 0 < r) (hθ : 0 < θ)
    (hθr : θ+r=1) (hk : 0 < k) (hk1 : k < 1) :
    term r (1-k)+term θ k = bernKL k θ := by
  unfold term bernKL bitEntropy FranklV10Coupling.entropyTerm
  rw [Real.log_div hr.ne' (sub_pos.mpr hk1).ne',Real.log_div hθ.ne' hk.ne']
  rw [show 1-θ=r by linarith]
  ring
theorem literal_endpoints (r θ a α β : ℝ) (hr : 0 < r) (hθ : 0 < θ)
    (hθr : θ+r=1) (hβ : 0 < β) (hαβ : β < α) (hα1 : α < 1)
    (hA : (α-β)*a=1-β) :
    loss r θ a α β 0 0 = bernKL β θ ∧ loss r θ a α β 1 1 = bernKL α θ := by
  have hA' : (α-β)*(a-1) = 1-α := by nlinarith only [hA]
  constructor
  · simp only [loss,sub_zero,hA,mul_zero,one_mul,mul_one,zero_add]
    unfold term
    simp only [zero_mul,zero_add,add_zero]
    exact bern_eq_terms r θ β hr hθ hθr hβ (hαβ.trans hα1)
  · simp only [loss,hA',mul_one,sub_self,mul_zero,add_zero]
    unfold term
    simp only [zero_mul,zero_add,add_zero]
    exact bern_eq_terms r θ α hr hθ hθr (hβ.trans hαβ) hα1
private theorem continuous_term_fixed (q : ℝ) (hq : 0 < q) :
    Continuous (fun p : ℝ => term p q) := by
  have E : (fun p : ℝ => term p q) = fun p => -FranklV10Coupling.entropyTerm p-p*log q := by
    funext p
    by_cases h : p=0
    · simp [h,term,FranklV10Coupling.entropyTerm]
    · unfold term FranklV10Coupling.entropyTerm
      rw [Real.log_div h hq.ne']
      ring
  rw [E]
  exact FranklV10Coupling.entropyTerm_continuous.neg.sub (continuous_id.mul continuous_const)
theorem loss_continuous_in_forecast (r θ a α β y : ℝ)
    (hy : y ∈ Ioo (0:ℝ) 1) (hAy : y < a) (hβ : 0 < β) (hαβ : β < α) :
    Continuous (fun p => loss r θ a α β p y) := by
  unfold loss
  have h0 := mul_pos (sub_pos.mpr hαβ) (sub_pos.mpr hAy)
  have h1 := mul_pos (hβ.trans hαβ) hy.1
  have h2 := mul_pos hβ (sub_pos.mpr hy.2)
  exact (continuous_const.add ((continuous_term_fixed _ h1).comp (continuous_const.mul continuous_id))).add
    ((continuous_term_fixed _ h2).comp (continuous_const.mul (continuous_const.sub continuous_id)))
private theorem bern_continuous (m : ℝ) : Continuous (bernKL m) := by
  unfold bernKL bitEntropy
  have hh := FranklV10Coupling.entropyTerm_continuous
  exact ((hh.add (hh.comp (continuous_const.sub continuous_id))).neg.sub
    (continuous_id.mul continuous_const)).sub ((continuous_const.sub continuous_id).mul continuous_const)
theorem YZ813_pointwise (m d p ξ : ℝ)
    (hm : m ∈ Icc (0.6112:ℝ) 0.91324)
    (hd₀ : (0.08676:ℝ)*(1-0.08676) ≤ d) (hd₁ : d ≤ m*(1-m))
    (hp : p ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Icc (0:ℝ) 1)
    (hsupport : ∀ j, 0 < FranklV22YZStoppedTransfer.stoppedActual θ p j →
      0 < FranklV22YZStoppedTransfer.stoppedRef θ m d ξ j) :
    (0.018*θ/L)*bernKL m p ≤ FranklV22YZStoppedTransfer.stoppedKL θ m d p ξ := by
  classical
  obtain ⟨hθ,hθ1,hr,hrb,ht₀,ht₁,hL⟩ := official_constants
  let t := r*d
  have htlo : t0 ≤ t := by
    unfold t0 t
    nlinarith only [mul_le_mul_of_nonneg_left hd₀ hr.le]
  have ht : 0 < t := lt_trans (by norm_num : (0:ℝ)<0.038) (ht₀.trans_le htlo)
  have htup : t ≤ r*m*(1-m) := by
    unfold t
    nlinarith only [mul_le_mul_of_nonneg_left hd₁ hr.le]
  have hti : t < m := by
    have hm0 : 0 < m := by linarith [hm.1]
    have h := mul_lt_mul_of_pos_right (show r*(1-m)<1 by nlinarith [mul_pos hr hm0]) hm0
    nlinarith
  have hm' : m ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [hm.1,hm.2]
  have htθ : 0 < θ := by linarith
  have hθr : θ+r=1 := by unfold r; ring
  have hLp : 0 < L := by linarith
  obtain ⟨hβ,hαβ,hα1,ha⟩ := support_parameter m t hm.1 hm'.2 ht htup
  let α := FranklV23YZStoppedParameters.α m t
  let β := FranklV23YZStoppedParameters.β m t
  let a := FranklV23YZStoppedParameters.a m t
  have hA : (α-β)*a=1-β := by
    change (α-β)*((1-β)/(α-β))=1-β
    rw [mul_div_cancel₀ _ (sub_pos.mpr hαβ).ne']
  obtain ⟨hx,hfit,hz₁,hz₂,hz₀⟩ := exact_center m t hm.1 hm'.2 ht htup
  have hs₀ := FranklV23YZStoppedEndpoints.endpoint_actual_binary t t0 θ L m ht₀.le ht₁.le htlo hθ.le hθ1 hL.le hm hti hα1
  obtain ⟨E0,E1⟩ := literal_endpoints r θ a α β hr htθ hθr hβ hαβ hα1 hA
  have heq : θ*(0.018/L)=0.018*θ/L := by ring
  have hLo : θ*(0.018/L)*bernKL m 0 ≤ loss r θ a α β 0 0 := by rw [E0,heq]; exact hs₀.1.le
  have hHi : θ*(0.018/L)*bernKL m 1 ≤ loss r θ a α β 1 1 := by rw [E1,heq]; exact hs₀.2.le
  have hMain := global_fitted_comparison a r θ α β m (0.018/L) (m-t) hr htθ hθr hβ hαβ ha
    (by positivity) hm' hx hfit hz₀ hz₁ hz₂ hLo hHi
  have hLiteral : FranklV22YZStoppedTransfer.stoppedKL θ m d p ξ = loss r θ a α β p ξ := by
    unfold FranklV22YZStoppedTransfer.stoppedKL
    rw [Fin.sum_univ_three]
    change term r (1-α*ξ-β*(1-ξ))+term (θ*p) (α*ξ)+term (θ*(1-p)) (β*(1-ξ)) = _
    unfold loss
    rw [show 1-α*ξ-β*(1-ξ)=(α-β)*(a-ξ) by nlinarith only [hA]]
  rw [hLiteral]
  by_cases hξ₀ : ξ = 0
  · have hp₀ : p = 0 := by
      by_contra! hn
      have h := hsupport 1 (show 0 < θ*p from mul_pos htθ (lt_of_le_of_ne hp.1 (Ne.symm hn)))
      change 0 < α*ξ at h
      rw [hξ₀,mul_zero] at h
      exact (lt_irrefl 0 h)
    rw [hξ₀,hp₀,← heq]
    exact hLo
  by_cases hξ₁ : ξ = 1
  · have hp₁ : p = 1 := by
      by_contra! hn
      have h := hsupport 2 (show 0 < θ*(1-p) from mul_pos htθ (sub_pos.mpr (lt_of_le_of_ne hp.2 hn)))
      change 0 < β*(1-ξ) at h
      rw [hξ₁,sub_self,mul_zero] at h
      exact (lt_irrefl 0 h)
    rw [hξ₁,hp₁,← heq]
    exact hHi
  have hξ' : ξ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hξ.1 (Ne.symm hξ₀),lt_of_le_of_ne hξ.2 hξ₁⟩
  have hay : ξ < a := by have : 0 < r/θ := div_pos hr htθ; linarith [hξ'.2]
  let I := fitInv a (r/θ) (div_nonneg hr.le htθ.le) ha
  have hinter : ∀ z ∈ Ioo (0:ℝ) 1, (0.018*θ/L)*bernKL m z ≤ loss r θ a α β z ξ := by
    intro z hz
    have hzC : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
    have HI := inverse_point a (r/θ) (div_nonneg hr.le htθ.le) ha z hz
    have HE := (fitInv_spec a (r/θ) (div_nonneg hr.le htθ.le) ha z hzC).2
    have hax : 0 < a-I z := by have : 0 < r/θ := div_pos hr htθ; linarith [HI.2]
    have h := actual_stopped_kl_minimum r θ a α β (I z) ξ hr htθ hβ hαβ hax (sub_pos.mpr hay)
      HI.1 HI.2 hξ'.1 hξ'.2
      (show 0 < fit a (r/θ) (I z) by rw [HE]; exact hz.1)
      (show fit a (r/θ) (I z) < 1 by rw [HE]; exact hz.2)
    change fit a (r/θ) (I z)=z at HE
    change loss r θ a α β (fit a (r/θ) (I z)) (I z) ≤ loss r θ a α β (fit a (r/θ) (I z)) ξ at h
    rw [HE] at h
    rw [← heq]
    exact (hMain z hzC).trans h
  have hc : Continuous (fun z => (0.018*θ/L)*bernKL m z) := continuous_const.mul (bern_continuous m)
  have hC := isClosed_le hc (loss_continuous_in_forecast r θ a α β ξ hξ' hay hβ hαβ)
  have hpC : p ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  exact closure_minimal hinter hC hpC
theorem YZ813_averaged {J : Type*} [Fintype J] (w p ξ : J→ℝ) (m d : ℝ)
    (hm : m ∈ Icc (0.6112:ℝ) 0.91324)
    (hd₀ : (0.08676:ℝ)*(1-0.08676) ≤ d) (hd₁ : d ≤ m*(1-m))
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hmean : ∑ i,w i*p i=m) (hp : ∀ i,p i∈Icc 0 1)
    (hξ : ∀ i,ξ i∈Icc 0 1)
    (hSupport : ∀ i j,0<FranklV22YZStoppedTransfer.stoppedActual θ (p i) j →
      0<FranklV22YZStoppedTransfer.stoppedRef θ m d (ξ i) j) :
    0.018*θ*(bitEntropy m-∑ i,w i*bitEntropy (p i)) ≤
      L*(∑ i,w i*FranklV22YZStoppedTransfer.stoppedKL θ m d (p i) (ξ i)) := by
  have hL : 0 < L := lt_trans (by norm_num : (0:ℝ)<2.12) official_constants.2.2.2.2.2.2
  exact FranklV22YZStoppedTransfer.arbitrary_reference_stopped_average w p ξ θ L m d
    hL hw hw1 hmean hp hξ hSupport (fun x hx y hy hs => YZ813_pointwise m d x y hm hd₀ hd₁ hx hy hs)
end FranklV23YZStoppedFull
#print axioms FranklV23YZStoppedFull.YZ813_pointwise
#print axioms FranklV23YZStoppedFull.YZ813_averaged
