import Suite.FKSGroupGainClipEnergy

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- A nonnegative bounded external link coefficient costs at most one
D′ per unit when the second weight factor changes from w to z.
The support is the actual meeting relation on the high edges. -/
theorem gain_external_clip_error (ed : E→Finset V) (H : Finset E)
    (z w : E→ℝ) (a : E→E→ℝ) (κ : ℝ)
    (hκ : 0≤κ) (hw : ∀ e∈H,0≤w e ∧ w e≤z e)
    (hA : ∀ e∈H,∀ f∈blockers ed H e,a e f≤κ) :
    (∑ e∈H,∑ f∈blockers ed H e,a e f*w e*z f)-
      (∑ e∈H,∑ f∈blockers ed H e,a e f*w e*w f)≤κ*gainClipD ed H z w := by
  classical
  let d (e : E) := z e-w e
  have hd (e : E) (he : e∈H) : 0≤d e := sub_nonneg.mpr (hw e he).2
  have HS : (∑ e∈H,∑ f∈blockers ed H e,a e f*w e*z f)-
      (∑ e∈H,∑ f∈blockers ed H e,a e f*w e*w f) =
      ∑ e∈H,∑ f∈blockers ed H e,a e f*w e*d f := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    simp only [d]
    ring
  rw [HS]
  have HB : (∑ e∈H,∑ f∈blockers ed H e,a e f*w e*d f)≤
      κ*(∑ e∈H,w e*gainBlockerLoad ed H d e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    simp only [gainBlockerLoad,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    have Hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA e he f hf) (hw e he).1) (hd f (Finset.mem_filter.mp hf).1)
    simpa only [mul_assoc] using Hm
  have Hcross : (∑ e∈H,w e*gainBlockerLoad ed H d e)≤gainClipD ed H z w := by
    rw [gainBlockerLoad_weighted_symm ed H w d]
    apply Finset.sum_le_sum
    intro e he
    apply mul_le_mul_of_nonneg_left _ (hd e he)
    have H : gainBlockerLoad ed H w e≤gainBlockerLoad ed H z e :=
      Finset.sum_le_sum (fun f hf => (hw f (Finset.mem_filter.mp hf).1).2)
    linarith only [H]
  exact HB.trans (mul_le_mul_of_nonneg_left Hcross hκ)

/-- The actual clipped coordinates retain at least 99/100 of any
two-coordinate static reserve in the quantitative gain regime. -/
theorem gain_clipped_pair_static_reserve (z₁ z₂ y₁ y₂ ω : ℝ)
    (hz₁ : 0≤z₁) (hz₂ : 0≤z₂) (hy₁ : 0≤y₁) (hy₂ : 0≤y₂)
    (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (h₁ : z₁≤(1+ω)*y₁) (h₂ : z₂≤(1+ω)*y₂) :
    (99/100)*(z₁*z₂)≤(min y₁ z₁)*(min y₂ z₂) := by
  have H1 (z y : ℝ) (hz : 0≤z) (H : z≤(1+ω)*y) : (999/1000:ℝ)*z≤min y z := by
    have hd : 0<1+ω := by linarith only [hω0]
    have Hc : (999/1000:ℝ)*(1+ω)≤1 := by norm_num at hω ⊢; linarith only [hω]
    have hmul := mul_le_mul_of_nonneg_right Hc hz
    have Hz : (999/1000:ℝ)*z≤z/(1+ω) := (le_div_iff₀ hd).mpr (by nlinarith only [hmul])
    apply le_min _ (by linarith only [hz])
    exact Hz.trans ((div_le_iff₀ hd).mpr (by simpa only [mul_comm] using H))
  have HH := mul_le_mul (H1 z₁ y₁ hz₁ h₁) (H1 z₂ y₂ hz₂ h₂)
    (mul_nonneg (by norm_num) hz₂) (le_min hy₁ hz₁)
  have HR := mul_le_mul_of_nonneg_right (show (99/100:ℝ)≤(999/1000)^2 by norm_num)
    (mul_nonneg hz₁ hz₂)
  exact HR.trans (by convert HH using 1 <;> ring)

#print axioms gain_external_clip_error
#print axioms gain_clipped_pair_static_reserve
end
end FKS
