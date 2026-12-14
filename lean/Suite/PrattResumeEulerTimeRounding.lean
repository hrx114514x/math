import Suite.PrattResumeEulerFourTypical

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 4000000

def prattTimeEarlyCut (c ε T : ℝ) : ℕ := ⌊(c-ε/2)*T⌋₊
def prattTimeLateCut (β ε T : ℝ) : ℕ := ⌊Real.exp ((β+ε/2)*T)⌋₊
def prattTimeWindowLo (c ε T : ℝ) : ℕ := ⌈(c+ε/2)*T⌉₊
def prattTimeWindowHi (β ε T : ℝ) : ℕ := ⌊Real.exp ((β-ε/2)*T)⌋₊

/-- The literal rounding of the four source time scales. The supplied
window can use the smaller ε/2 margin and then contains the displayed
integer window with ε. -/
theorem pratt_time_source_rounding (c β ε : ℝ)
    (hε : 0<ε) (hc : ε<c) (hβ : ε<β) :
    ∃ T₀ : ℝ,∀ T≥T₀,
      let J := prattTimeEarlyCut c ε T
      let K := prattTimeLateCut β ε T
      let s := prattTimeWindowLo c ε T
      let t := prattTimeWindowHi β ε T
      0<T ∧ Real.log 2≤(ε/4)*T ∧
      c-ε≤(J:ℝ)/T ∧ Real.log (1+(K:ℝ))/T≤β+ε ∧
      (s:ℝ)/T≤c+ε ∧ β-ε≤Real.log (1+(t:ℝ))/T ∧ s≤t ∧
      ∀ k : ℕ,(c+ε)*T≤(k:ℝ)→(k:ℝ)≤Real.exp ((β-ε)*T)→k∈Finset.Icc s t := by
  let d := β-ε/2
  let h := c+ε/2
  let T₀ := max (8/ε+1) (2*(h+1)/d^2)
  have hd : 0<d := by unfold d; linarith
  have hh : 0<h := by unfold h; linarith
  refine ⟨T₀,?_⟩
  intro T hT
  dsimp only
  let J := prattTimeEarlyCut c ε T
  let K := prattTimeLateCut β ε T
  let s := prattTimeWindowLo c ε T
  let t := prattTimeWindowHi β ε T
  have hT₁ := (le_max_left (8/ε+1) (2*(h+1)/d^2)).trans hT
  have hT₂ := (le_max_right (8/ε+1) (2*(h+1)/d^2)).trans hT
  have hT1 : 1≤T := by linarith [show 0≤8/ε by positivity]
  have hT0 : 0<T := by linarith
  have hεT : 8≤ε*T := by
    have HH := (div_le_iff₀ hε).mp (show 8/ε≤T by linarith)
    linarith only [HH]
  have hLg : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hJ : c-ε≤(J:ℝ)/T := by
    have HL := Nat.lt_floor_add_one ((c-ε/2)*T)
    change (c-ε/2)*T<(J:ℝ)+1 at HL
    apply (le_div_iff₀ hT0).mpr
    nlinarith only [HL,hεT]
  have hK : Real.log (1+(K:ℝ))/T≤β+ε := by
    have HK : (K:ℝ)≤Real.exp ((β+ε/2)*T) := Nat.floor_le (by positivity)
    have HP : 1≤Real.exp ((β+ε/2)*T) :=
      Real.one_le_exp (mul_nonneg (by linarith) hT0.le)
    have HH := Real.log_le_log (show 0<1+(K:ℝ) by positivity)
      (show 1+(K:ℝ)≤2*Real.exp ((β+ε/2)*T) by linarith only [HK,HP])
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at HH
    apply (div_le_iff₀ hT0).mpr
    nlinarith only [HH,hLg,hεT]
  have hs' : (s:ℝ)<h*T+1 := Nat.ceil_lt_add_one (by positivity)
  have hs : (s:ℝ)/T≤c+ε := by
    apply (div_le_iff₀ hT0).mpr
    unfold h at hs'
    nlinarith only [hs',hεT]
  have ht : β-ε≤Real.log (1+(t:ℝ))/T := by
    have Ht := Nat.lt_floor_add_one (Real.exp (d*T))
    have HH : d*T≤Real.log (1+(t:ℝ)) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by
        change Real.exp (d*T)<(t:ℝ)+1 at Ht
        linarith only [Ht])
    apply (le_div_iff₀ hT0).mpr
    unfold d at HH
    nlinarith only [HH,mul_pos hε hT0]
  have hst : s≤t := by
    apply (Nat.le_floor_iff (by positivity : 0≤Real.exp (d*T))).mpr
    have HT := (div_le_iff₀ (sq_pos_of_pos hd)).mp hT₂
    have He := Real.pow_div_factorial_le_exp (d*T) (by positivity) 2
    norm_num at He
    have Hmul := mul_le_mul_of_nonneg_right HT hT0.le
    have hsQ : h*T+1≤(h+1)*T := by linarith only [hT1]
    have hhQ : (h+1)*T≤(d*T)^2/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      convert Hmul using 1 <;> ring
    exact hs'.le.trans (hsQ.trans (hhQ.trans He))
  refine ⟨hT0,by nlinarith only [hLg,hεT],hJ,hK,hs,ht,hst,?_⟩
  intro k hklo hkhi
  apply Finset.mem_Icc.mpr
  refine ⟨?_,?_⟩
  · have H := ((div_le_iff₀ hT0).mp hs).trans hklo
    exact_mod_cast H
  · apply (Nat.le_floor_iff (by positivity : 0≤Real.exp (d*T))).mpr
    exact hkhi.trans (Real.exp_le_exp.mpr (by unfold d; nlinarith only [mul_pos hε hT0]))

#print axioms pratt_time_source_rounding
end
end Pratt
