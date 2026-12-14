import Suite.PrattResumeLabelDepthSamplingPrefixScales
import Suite.PrattResumeLabelGenericSignedDyadCumulative
import Suite.PrattResumePointwiseSuccessors
import Suite.PrattResumeLabelDepthPrimeNormRate
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_depth_small_child_multiplier_prefix :
    ∃ C : ℝ,0<C ∧ ∀ᶠ v : ℝ in atTop, ∀ q : ℕ,q.Prime→
      (((Finset.Icc 1 ⌊Real.exp v⌋₊).filter (fun m=>(m*q+1).Prime)).card:ℝ)
        ≤ C*Real.exp v/v := by
  let K : ℝ := 250000*Real.exp 2
  have hK : 0<K := by unfold K; positivity
  refine ⟨2*K+6,by positivity,?_⟩
  filter_upwards [pratt_label_depth_sampling_prefix_scales (1/2) (by norm_num) (by norm_num),
    eventually_ge_atTop (2:ℝ)] with v hSc hv q hq
  obtain ⟨hv₁,hT,hN,hTM,hTI,hLs⟩:=hSc
  let T := prattLabelSamplingThreshold v
  let N := ⌊Real.exp v⌋₊
  let f (m : ℕ) : ℂ := if (m*q+1).Prime then 1 else 0
  have hv₀ : 0<v := by linarith
  have hN₀ : (N:ℝ)≤Real.exp v := Nat.floor_le (Real.exp_pos _).le
  have hr : v^(-(5/4:ℝ))≤v⁻¹ := by
    simpa only [Real.rpow_neg hv₀.le,Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hv₁ (by norm_num : (-(5/4:ℝ))≤ -1))
  have hT₂ : T≤N := by
    unfold T N prattLabelSamplingThreshold
    exact Nat.floor_mono (Real.exp_le_exp.mpr (sub_le_self _ (Real.sqrt_nonneg _)))
  have hTlog : (3/4:ℝ)*v≤Real.log (T:ℝ) := by simpa only [show (1:ℝ)-1/2/2=3/4 by norm_num] using (hLs T le_rfl hT₂).1
  have hTtwo : 2≤T := by
    by_contra! hn
    have e : T=1 := by change 0<T at hT; omega
    norm_num [e] at hTlog
    linarith
  have sum_eq (P : Finset ℕ) :
      (∑ m∈P,f m)=(((P.filter fun m=>(m*q+1).Prime).card:ℝ):ℂ) := by
    unfold f
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    push_cast
    rfl
  have hSmall (n : ℕ) (_ : n≤N) (hn : n/2<T) :
      ‖(∑ m∈Finset.Icc 1 n,f m)-(n:ℂ)*0‖≤4*(N:ℝ)/v := by
    rw [sum_eq,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    have hc := Finset.card_le_card (Finset.filter_subset (fun m=>(m*q+1).Prime) (Finset.Icc 1 n))
    have hc' : (Finset.Icc 1 n).card=n := by simp
    rw [hc'] at hc
    have he : n≤2*T := by omega
    calc
      _ ≤ (n:ℝ) := by exact_mod_cast hc
      _ ≤ 2*(T:ℝ) := by exact_mod_cast he
      _ ≤ 4*(N:ℝ)*v⁻¹ := by nlinarith only [hTM,mul_le_mul_of_nonneg_left hr (show 0≤4*(N:ℝ) by positivity)]
      _ = _ := by ring
  have hDyad (x : ℕ) (hx : T≤x) (hxN : 2*x≤N) :
      ‖(∑ m∈Finset.Icc (x+1) (2*x),f m)-(x:ℂ)*0‖≤(x:ℝ)*(2*K/v) := by
    have hx₂ := hTtwo.trans hx
    have hlg : (3/4:ℝ)*v≤Real.log (x:ℝ) := by simpa only [show (1:ℝ)-1/2/2=3/4 by norm_num] using
      (hLs x hx (by omega)).1
    have hlog : 0<Real.log (x:ℝ) := (show 0<(3/4:ℝ)*v by positivity).trans_le hlg
    rw [sum_eq,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    have he : (((Finset.Icc (x+1) (2*x)).filter (fun m=>(m*q+1).Prime)).card:ℝ)=
        (dyadicPrimeSuccessorCount x q:ℝ) := by
      have hEq : Finset.Icc (x+1) (2*x)=Finset.Ioc x (2*x) := by
        ext m; simp only [Finset.mem_Icc,Finset.mem_Ioc]; omega
      rw [hEq]
      unfold dyadicPrimeSuccessorCount
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      norm_cast
    rw [he]
    apply (pratt_pointwise_successor_dyad x q hx₂ hq).trans
    apply (div_le_iff₀ hlog).mpr
    have H : (1:ℝ)/2≤Real.log (x:ℝ)/v := (le_div_iff₀ hv₀).mpr (by linarith)
    have e := mul_le_mul_of_nonneg_left H (show 0≤2*K*(x:ℝ) by positivity)
    change K*(x:ℝ)≤_
    linarith only [e,show (x:ℝ)*(2*K/v)*Real.log (x:ℝ)=2*K*(x:ℝ)*(Real.log (x:ℝ)/v) by ring]
  have hOdd (n : ℕ) (_ : n≤N) (hn : T≤n/2) (_ : n≠2*(n/2)) :
      ‖f n-0‖≤((n/2:ℕ):ℝ)*(2/v) := by
    have h₀ : ‖f n‖≤1 := by unfold f; split_ifs <;> simp
    have hTi : 1/(T:ℝ)≤2/v :=
      hTI.trans (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤2))
    have hTp : 0<(T:ℝ) := by exact_mod_cast hT
    have H := (div_le_iff₀ hTp).mp hTi
    rw [sub_zero]
    exact h₀.trans (H.trans (by
      rw [mul_comm (2/v)]
      gcongr))
  have H := pratt_label_complex_dyadic_half_cumulative f N T 0 (4*(N:ℝ)/v)
    (2*K/v) (2/v) (by positivity) (by positivity) (by positivity) hSmall hDyad hOdd
  rw [sum_eq,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at H
  exact H.trans ((show (N:ℝ)*(2*K/v+2/v)+4*(N:ℝ)/v=(2*K+6)*(N:ℝ)/v by ring).le.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀ (by positivity)) hv₀.le))

#print axioms pratt_label_depth_small_child_multiplier_prefix
end
end Pratt
