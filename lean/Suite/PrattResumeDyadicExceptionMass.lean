import Suite.PrattResumeHeightEndpointMass

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem pratt_log_ratio_monotone (x y : ℝ) (hx : Real.exp 1≤x) (hxy : x≤y) :
    x/Real.log x≤y/Real.log y := by
  have hxp : 0<x := (Real.exp_pos _).trans_le hx
  have hyp : 0<y := hxp.trans_le hxy
  have hL : 1≤Real.log x := by rw [←Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hx
  have hL' : 1≤Real.log y := hL.trans (Real.log_le_log hxp hxy)
  have H : 1≤y/x := (le_div_iff₀ hxp).mpr (by simpa)
  have Hlog := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [Real.log_div hyp.ne' hxp.ne'] at Hlog
  have H' : y/x-1≤(y/x-1)*Real.log x := by
    exact (show (y/x-1)≤(y/x-1)*1 by simp).trans
      (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr H))
  have H'' : Real.log y≤(y/x)*Real.log x := by nlinarith only [Hlog,H']
  apply (div_le_div_iff₀ (by linarith only [hL]) (by linarith only [hL'])).mpr
  have HF := mul_le_mul_of_nonneg_right H'' hxp.le
  convert HF using 1 <;> (try field_simp) <;> ring

/-- Uniform dyadic exceptional counts transfer to reciprocal weight
    without any Prime Number Theorem, and with the true logarithmic
    bottleneck v/log v retained. -/
theorem pratt_dyadic_exception_mass (σ : ℕ) (E : Finset ℕ) (I : Finset ℕ)
    (D : ℕ→Finset ℕ) (v₀ K c : ℝ)
    (hV : Real.exp 1≤v₀) (hK : 0≤K) (hc : 0≤c)
    (hCover : E⊆I.biUnion D)
    (hI : ∀ i∈I,v₀≤(i:ℝ)*Real.log 2)
    (hRoots : ∀ i∈I,∀ q∈D i,4≤q ∧ (2:ℕ)^i≤q)
    (hCount : ∀ i∈I,((D i).card:ℝ)≤K*(2:ℝ)^i*
      Real.exp (-c*((i:ℝ)*Real.log 2)/Real.log ((i:ℝ)*Real.log 2))) :
    (∑ q∈E,prattLogWeight σ q)≤K*(I.card:ℝ)*Real.exp (-c*v₀/Real.log v₀) := by
  classical
  let w := prattLogWeight σ
  have hw (q : ℕ) : 0≤w q := by
    have H : 0≤Real.log (q:ℝ) := by
      by_cases h : q=0
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    unfold w prattLogWeight
    positivity
  have HLog₂ : (1/2:ℝ)≤Real.log 2 := by simpa [prattScale] using prattScale_half_le 0
  have HLog₄ : 1≤Real.log 4 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [HLog₂]
  have Hrow (i : ℕ) (hi : i∈I) :
      ∑ q∈D i,w q≤K*Real.exp (-c*v₀/Real.log v₀) := by
    have HQ (q : ℕ) (hq : q∈D i) : w q≤1/(2:ℝ)^i := by
      obtain ⟨hqp,hqi⟩:=hRoots i hi q hq
      have hLq : 1≤Real.log (q:ℝ) := HLog₄.trans
        (Real.log_le_log (by norm_num : (0:ℝ)<4) (by exact_mod_cast hqp))
      have hQI : (2:ℝ)^i≤q := by exact_mod_cast hqi
      unfold w prattLogWeight
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have H := mul_le_mul_of_nonneg_left (one_le_pow₀ hLq : (1:ℝ)≤(Real.log (q:ℝ))^σ)
        (show 0≤(q:ℝ) by positivity)
      exact hQI.trans (by simpa only [mul_one] using H)
    have Hc := pratt_log_ratio_monotone v₀ ((i:ℝ)*Real.log 2) hV (hI i hi)
    have hExp : Real.exp (-c*((i:ℝ)*Real.log 2)/Real.log ((i:ℝ)*Real.log 2))≤
        Real.exp (-c*v₀/Real.log v₀) := by
      apply Real.exp_le_exp.mpr
      convert mul_le_mul_of_nonpos_left Hc (neg_nonpos.mpr hc) using 1 <;> ring
    calc
      _ ≤ ∑ _q∈D i,1/(2:ℝ)^i := Finset.sum_le_sum HQ
      _ = ((D i).card:ℝ)*(1/(2:ℝ)^i) := by simp
      _ ≤ (K*(2:ℝ)^i*Real.exp (-c*((i:ℝ)*Real.log 2)/Real.log ((i:ℝ)*Real.log 2)))*(1/(2:ℝ)^i) :=
        mul_le_mul_of_nonneg_right (hCount i hi) (by positivity)
      _ = K*Real.exp (-c*((i:ℝ)*Real.log 2)/Real.log ((i:ℝ)*Real.log 2)) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp hK
  calc
    _ ≤ ∑ q∈I.biUnion D,w q := Finset.sum_le_sum_of_subset_of_nonneg hCover (fun q _ _=>hw q)
    _ ≤ ∑ i∈I,∑ q∈D i,w q := pratt_biUnion_nonneg_sum I D w hw
    _ ≤ ∑ _i∈I,K*Real.exp (-c*v₀/Real.log v₀) := Finset.sum_le_sum Hrow
    _ = _ := by simp; ring

#print axioms pratt_dyadic_exception_mass
end
end Pratt
