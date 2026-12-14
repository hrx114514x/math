import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

namespace Pratt
open Set MeasureTheory Classical
open scoped Interval
noncomputable section
set_option maxHeartbeats 5500000

/-- Critical §5's true G_j numerator in the weighted P row. -/
def prattSeedCompanionG (j : ℕ) (Z t : ℝ) : ℝ :=
  (Real.log (Real.log Z/Real.log t))^(j-1)/((j-1).factorial:ℝ)

/-- Exact companion recursive kernel integral. The j+1 endpoint at
Z makes its primitive vanish; no analytic AP or sieve is inferred
from the calculus identity. -/
theorem pratt_seed_companion_kernel_integral (j : ℕ) (L Z : ℝ)
    (hj : 1≤j) (hL : 1<L) (hLZ : L≤Z) :
    (∫ t in L..Z,prattSeedCompanionG j Z t/(t*Real.log t)) =
      prattSeedCompanionG (j+1) Z L := by
  let g (t : ℝ) := Real.log (Real.log Z/Real.log t)
  have hZ : 1<Z := hL.trans_le hLZ
  have hZL : 0<Real.log Z := Real.log_pos hZ
  have hf (t : ℝ) (ht : 1<t) :
      HasDerivAt g (-1/(t*Real.log t)) t := by
    have ht0 : 0<t := zero_lt_one.trans ht
    have htl : 0<Real.log t := Real.log_pos ht
    have H := (Real.hasDerivAt_log htl.ne').comp t (Real.hasDerivAt_log ht0.ne')
    have H' := (hasDerivAt_const t (Real.log (Real.log Z))).sub H
    have he : g =ᶠ[nhds t] (fun x=>Real.log (Real.log Z)-Real.log (Real.log x)) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      have Hx : 0<Real.log x := Real.log_pos hx
      exact Real.log_div hZL.ne' Hx.ne'
    have H₂ : HasDerivAt g (0-(Real.log t)⁻¹*t⁻¹) t := H'.congr_of_eventuallyEq he
    convert H₂ using 1
    field_simp [ht0.ne',htl.ne']
    ring
  have hd (t : ℝ) (ht : t∈[[L,Z]]) :
      HasDerivAt (fun x=>-(g x)^j/(j.factorial:ℝ))
        (prattSeedCompanionG j Z t/(t*Real.log t)) t := by
    have ht1 : 1<t := hL.trans_le ((uIcc_of_le hLZ ▸ ht).1)
    have ht0 : 0<t := zero_lt_one.trans ht1
    have htL : 0<Real.log t := Real.log_pos ht1
    have H := (((hf t ht1).pow j).neg.div_const (j.factorial:ℝ))
    convert H using 1
    unfold prattSeedCompanionG
    change g t^(j-1)/((j-1).factorial:ℝ)/(t*Real.log t)=_
    have hj0 : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
    have Hfact : (j.factorial:ℝ)=(j:ℝ)*((j-1).factorial:ℝ) := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      simp [Nat.factorial_succ,Nat.cast_mul]
    rw [Hfact]
    field_simp [hj0.ne',ht0.ne',htL.ne',show (((j-1).factorial:ℕ):ℝ)≠0 by positivity]
    ring
  have hcon : ContinuousOn (fun t=>prattSeedCompanionG j Z t/(t*Real.log t)) [[L,Z]] := by
    have htl (x : ℝ) (hx : x∈[[L,Z]]) : 1<x := hL.trans_le ((uIcc_of_le hLZ ▸ hx).1)
    have HLog : ContinuousOn (fun x : ℝ=>Real.log x) [[L,Z]] :=
      continuousOn_id.log (fun x hx=>(zero_lt_one.trans (htl x hx)).ne')
    have Hg : ContinuousOn g [[L,Z]] :=
      (continuousOn_const.div HLog (fun x hx=>(Real.log_pos (htl x hx)).ne')).log
        (fun x hx=>div_ne_zero hZL.ne' (Real.log_pos (htl x hx)).ne')
    unfold prattSeedCompanionG
    exact ((Hg.pow _).div_const _).div (continuousOn_id.mul HLog)
      (fun x hx=>mul_ne_zero (zero_lt_one.trans (htl x hx)).ne' (Real.log_pos (htl x hx)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcon.intervalIntegrable]
  have hgZ : g Z=0 := by dsimp [g]; rw [div_self hZL.ne',Real.log_one]
  rw [hgZ,zero_pow (by omega : j≠0)]
  unfold prattSeedCompanionG
  rw [Nat.add_sub_cancel]
  change -(0:ℝ)/(j.factorial:ℝ)- -(g L)^j/(j.factorial:ℝ)= (g L)^j/(j.factorial:ℝ)
  ring

#print axioms pratt_seed_companion_kernel_integral
/-- Literal positive normalization of the companion step:
Z_j=P^(θ^j), input threshold p^(1/θ), output G_{j+1} at
Z_{j+1}=P^(θ^(j+1)). -/
theorem pratt_seed_companion_kernel_exact_row (j : ℕ) (P p θ : ℝ)
    (hj : 1≤j) (hP : 1<P) (hp : 1<p) (hθ : 0<θ)
    (hRange : p≤P^(θ^(j+1))) :
    (∫ t : ℝ in p^(1/θ)..P^(θ^j),
      prattSeedCompanionG j (P^(θ^j)) t/(t*Real.log t)) =
      prattSeedCompanionG (j+1) (P^(θ^(j+1))) p := by
  have hP0 : 0<P := zero_lt_one.trans hP
  have hp0 : 0<p := zero_lt_one.trans hp
  have hL : 1<p^(1/θ) := Real.one_lt_rpow hp (by positivity)
  have hR := Real.rpow_le_rpow hp0.le hRange (show 0≤1/θ by positivity)
  have hPow : θ^(j+1)*(1/θ)=θ^j := by
    rw [pow_succ]
    field_simp [hθ.ne']
  rw [←Real.rpow_mul hP0.le,hPow] at hR
  rw [pratt_seed_companion_kernel_integral j _ _ hj hL hR]
  unfold prattSeedCompanionG
  rw [Real.log_rpow hP0,Real.log_rpow hp0,Real.log_rpow hP0]
  have hEq : θ^j*Real.log P / ((1/θ)*Real.log p) = θ^(j+1)*Real.log P/Real.log p := by
    rw [pow_succ]
    field_simp [hθ.ne',(Real.log_pos hp).ne']
    ring
  rw [hEq]

#print axioms pratt_seed_companion_kernel_exact_row

end
end Pratt

