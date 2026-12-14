import Suite.PrattResumeLabelFirstRough

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelFirstMain (N : ℕ) (f : ℕ→ℝ) : ℝ :=
  ((N:ℝ)/Real.log (N:ℝ))*prattLabelPrimeChildModel N f

theorem pratt_label_log_near_double (X N : ℕ) (hX : 0<X)
    (hLo : 2*X≤N) (hHi : N≤2*X+1) :
    Real.log (X:ℝ)≤Real.log (N:ℝ) ∧ Real.log (N:ℝ)≤Real.log (X:ℝ)+2 := by
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hR := Real.log_le_log hNp
    (show (N:ℝ)≤3*(X:ℝ) from by exact_mod_cast (show N≤3*X by omega))
  rw [Real.log_mul (by norm_num) hXp.ne'] at hR
  exact ⟨Real.log_le_log hXp (by exact_mod_cast (show X≤N by omega)),
    by linarith only [hR,Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]⟩

theorem pratt_label_first_model_half_step (X N : ℕ)
    (hLo : 2*X≤N) (hHi : N≤2*X+1) (hU : 4≤Real.log (X:ℝ))
    (f : ℕ→ℝ) (hf : ∀ q,q.Prime→|f q|≤Real.log (q:ℝ)) :
    |2*prattLabelFirstMain X f-prattLabelFirstMain N f|≤
      (40+16*prattLabelMertensError)*(X:ℝ)/Real.sqrt (Real.log (X:ℝ)) := by
  let U := Real.log (X:ℝ)
  let V := Real.log (N:ℝ)
  let s := Real.sqrt U
  let E := prattLabelMertensError
  have hE : 0≤E := pratt_label_mertens_error_nonneg
  change 4≤U at hU
  have hUp : 0<U := by linarith
  have hs : 0<s := Real.sqrt_pos.mpr hUp
  have hSq : s^2=U := Real.sq_sqrt hUp.le
  have hS : 2≤s := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)] using
      Real.sqrt_le_sqrt (show (2:ℝ)^2≤U by linarith)
  have hsU : s≤U := by nlinarith only [hSq,hS,mul_nonneg hs.le (show 0≤s-1 by linarith)]
  have hX : 0<X := by
    by_contra H
    have HX : X=0 := by omega
    change 4≤Real.log (X:ℝ) at hU
    rw [HX,Nat.cast_zero,Real.log_zero] at hU
    norm_num at hU
  have hXp : 0<(X:ℝ) := by exact_mod_cast hX
  have hN : 0<N := by omega
  have hXle : X≤N := by omega
  have ⟨hUV,hVU⟩ := pratt_label_log_near_double X N hX hLo hHi
  change U≤V at hUV
  change V≤U+2 at hVU
  have hVp : 0<V := hUp.trans_le hUV
  have hXU : U≤(X:ℝ):= by
    have H := Real.add_one_le_exp U
    rw [Real.exp_log hXp] at H
    linarith
  have hXS : 1≤(X:ℝ)/s := (le_div_iff₀ hs).mpr (by linarith only [hsU,hXU])
  let B₁ := prattLabelPrimeChildModel X f
  let B₂ := prattLabelPrimeChildModel N f
  let B₀ := ∑ q∈(prattLabelSourceCutoff X).filter Nat.Prime,f q/((q:ℝ)-1)
  have H₁ : |B₁-B₀|≤2*(s+2*E) := by
    have H := pratt_label_first_model_extend X X le_rfl hU f hf
    exact H.trans_eq (by unfold s E; ring)
  have H₂ : |B₂-B₀|≤2*(V-U+s+2*E) := pratt_label_first_model_extend X N hXle hU f hf
  have hB : |B₁-B₂|≤(6+4*E)*s := by
    rw [show B₁-B₂=(B₁-B₀)+(B₀-B₂) by ring]
    have H₂' : |B₀-B₂|≤2*(V-U+s+2*E) := by rwa [abs_sub_comm]
    refine (abs_add_le _ _).trans ((add_le_add H₁ H₂').trans ?_)
    nlinarith only [hVU,hS,hE,mul_nonneg hE (show 0≤s-2 by linarith)]
  have hlog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hB₂ : |B₂|≤4*V := (pratt_label_prime_child_model_rough N hN f hf).trans (by linarith)
  have hDiff : |(2*(X:ℝ))/U-(N:ℝ)/V|≤(4*(X:ℝ)/U+1)/V := by
    have hn0 : (0:ℝ)≤(N:ℝ)-2*(X:ℝ) := sub_nonneg.mpr (by exact_mod_cast hLo)
    have hn1 : (N:ℝ)-2*(X:ℝ)≤1 := by
      apply (sub_le_iff_le_add).mpr
      rw [add_comm]
      exact_mod_cast hHi
    rw [show 2*(X:ℝ)/U-(N:ℝ)/V=
      (2*(X:ℝ)*(V-U)/(U*V))-(((N:ℝ)-2*(X:ℝ))/V) by field_simp [hUp.ne',hVp.ne']; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hUV)) (by positivity)),
      abs_of_nonneg (div_nonneg hn0 hVp.le)]
    calc
      _ ≤ (2*(X:ℝ)*2/(U*V))+1/V := add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hVU]) (by positivity))
          (by positivity)) (div_le_div_of_nonneg_right hn1 hVp.le)
      _ = _ := by rw [add_div,div_div]; ring
  have hUVS : (X:ℝ)/U≤(X:ℝ)/s := div_le_div_of_nonneg_left hXp.le hs hsU
  have HC₁ : (2*(X:ℝ)/U)*|B₁-B₂|≤(12+8*E)*(X:ℝ)/s := by
    refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq ?_
    rw [←hSq]
    field_simp [hs.ne'] <;> ring
  have HC₂ : |2*(X:ℝ)/U-(N:ℝ)/V| * |B₂|≤20*(X:ℝ)/s := by
    have H := mul_le_mul hDiff hB₂ (abs_nonneg _) (show 0≤(4*(X:ℝ)/U+1)/V by positivity)
    refine H.trans ?_
    rw [show ((4*(X:ℝ)/U+1)/V)*(4*V)=16*((X:ℝ)/U)+4 by field_simp [hUp.ne',hVp.ne']; ring]
    rw [show 20*(X:ℝ)/s=20*((X:ℝ)/s) by ring]
    linarith only [hUVS,hXS]
  change |2*((X:ℝ)/U*B₁)-(N:ℝ)/V*B₂|≤(40+16*E)*(X:ℝ)/s
  rw [show 2*((X:ℝ)/U*B₁)-(N:ℝ)/V*B₂=
    (2*(X:ℝ)/U)*(B₁-B₂)+(2*(X:ℝ)/U-(N:ℝ)/V)*B₂ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*(X:ℝ)/U),abs_mul]
  refine (add_le_add HC₁ HC₂).trans ?_
  calc
    _ = (32+8*E)*((X:ℝ)/s) := by ring
    _ ≤ (40+16*E)*((X:ℝ)/s) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

#print axioms pratt_label_first_model_half_step
end
end Pratt
