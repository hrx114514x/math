import Suite.PrattResumeIteratesActualCorollary

namespace Pratt
open Filter
noncomputable section

/-- Log-log ambient scale and the true scale of every n in the actual
source dyad differ by at most log 2; no PNT or floor approximation. -/
theorem pratt_iterates_loglog_real_dyad (x : ℝ) (hx : 2≤x) (n : ℕ)
    (hlo : x<(n:ℝ)) (hhi : (n:ℝ)≤2*x) :
    Real.log (Real.log x)≤Real.log (Real.log (n:ℝ)) ∧
      Real.log (Real.log (n:ℝ))≤Real.log (Real.log x)+Real.log 2 := by
  have x0 : 0<x := by linarith
  have x1 : 1<x := by linarith
  have logx := Real.log_pos x1
  have hL := Real.log_le_log x0 hlo.le
  have N2 : (n:ℝ)≤x^2 := by
    have E := mul_le_mul_of_nonneg_left hx x0.le
    nlinarith only [hhi,E]
  have hU := Real.log_le_log (x0.trans hlo) N2
  rw [Real.log_pow] at hU
  push_cast at hU
  exact ⟨Real.log_le_log logx hL,
    (Real.log_le_log (logx.trans_le hL) hU).trans_eq (by
      rw [Real.log_mul (by norm_num) logx.ne']
      ring)⟩

/-- The maximum corollary with the genuinely sampled `log log n` in
the denominator, rather than its dyadic ambient approximation. -/
theorem pratt_euler_max_from_uniform_ratio_actual_loglog (ε : ℝ) (he : 0<ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 2≤x → Real.log (Real.log x)=T →
      ∀ n : ℕ, x<(n:ℝ) → (n:ℝ)≤2*x →
      (∀ k : ℕ, 0<k →
        |(phiAt n k:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(phiAt n (k+1):ℝ))-
          prattEulerTargetProfile T k|≤ε/4) →
      ∃ k : ℕ, 0<k ∧
        (∀ j : ℕ, 0<j → prattEulerConsecutiveRatio n j≤prattEulerConsecutiveRatio n k) ∧
        |prattEulerConsecutiveRatio n k/
          (Real.exp Real.eulerMascheroniConstant*Real.log (Real.log (n:ℝ)))-1|≤ε := by
  have hE : 0<ε/2 := by positivity
  filter_upwards [pratt_euler_max_from_uniform_ratio (ε/2) hE,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.log 2/(ε/2))] with T hU hT hScale
  intro x hx eT n hlo hhi hProfile
  have hn : 0<n := by
    exact_mod_cast (by linarith only [hx,hlo] : 0<(n:ℝ))
  have hInput (k : ℕ) (hk : 0<k) :
      |(phiAt n k:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(phiAt n (k+1):ℝ))-
        prattEulerTargetProfile T k|≤(ε/2)/2 := by
    convert hProfile k hk using 1 <;> ring
  obtain ⟨k,hk,hmax,hε⟩ := hU n hn hInput
  refine ⟨k,hk,hmax,?_⟩
  let K := Real.exp Real.eulerMascheroniConstant
  let U := Real.log (Real.log (n:ℝ))
  let r := prattEulerConsecutiveRatio n k
  obtain ⟨lo,hi⟩:=pratt_iterates_loglog_real_dyad x hx n hlo hhi
  rw [eT] at lo hi
  change T≤U at lo
  change U≤T+Real.log 2 at hi
  have T0 : 0<T := by linarith
  have U0 : 0<U := T0.trans_le lo
  have K0 : 0<K := Real.exp_pos _
  let q := T/U
  have q0 : 0≤q := div_nonneg T0.le U0.le
  have q1 : q≤1 := (div_le_one U0).mpr lo
  have eq : |q-1|=(U-T)/U := by
    rw [abs_of_nonpos (sub_nonpos.mpr q1)]
    dsimp [q]
    field_simp [U0.ne'] <;> ring
  have bound : |q-1|≤ε/2 := by
    rw [eq]
    apply (div_le_iff₀ U0).mpr
    have ht := (div_le_iff₀ hE).mp hScale
    have hh := mul_le_mul_of_nonneg_left lo hE.le
    nlinarith only [ht,hh,hi]
  change |r/(K*U)-1|≤ε
  have split : r/(K*U)-1=(r/(K*T)-1)*q+(q-1) := by
    dsimp [q]
    field_simp [K0.ne',U0.ne',T0.ne']
    <;> ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg q0]
  have hB := mul_le_mul hε q1 q0 (by positivity : 0≤ε/2)
  linarith only [hB,bound]

#print axioms pratt_iterates_loglog_real_dyad
#print axioms pratt_euler_max_from_uniform_ratio_actual_loglog
end
end Pratt
