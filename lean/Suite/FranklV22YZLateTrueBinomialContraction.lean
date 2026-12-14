import Suite.FranklV22YZLateGibbsTail
import Suite.FranklV22YZBernoulliFenchel

namespace FranklV22YZLateActualGibbs.Kernel
open Real Set
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZBernoulliFenchel (Z z_pos bernoulli_Fenchel actual_Fenchel_interior_contact)

theorem ξ_pos (K : Kernel) : 0<K.ξ := by linarith [K.hx.1]
theorem ξ_eta (K : Kernel) : K.ξ*K.η=1 := by unfold η; field_simp [K.ξ_pos.ne']

private theorem channel_log_domination (K : Kernel) (t : ℝ) :
    K.ξ*log (Z K.g (K.η*(t+K.c*log (K.Sumτ t))))≤log (Z K.w t) := by
  let h := K.η*(t+K.c*log (K.Sumτ t))
  have q := K.Gibbs_F_nonnegative t
  have H : h≤log (((1-K.g)/K.g)*(K.Pow t-1)) := by unfold h F at *; linarith
  have P : 0<((1-K.g)/K.g)*(K.Pow t-1) :=
    mul_pos (div_pos (sub_pos.mpr K.hg.2) K.hg.1) (sub_pos.mpr (K.Pow_lt t))
  have V := exp_le_exp.mpr H
  rw [exp_log P] at V
  have V' := mul_le_mul_of_nonneg_left V K.hg.1.le
  have A : K.g*(((1-K.g)/K.g)*(K.Pow t-1))=(1-K.g)*(K.Pow t-1) := by
    field_simp [K.hg.1.ne']
  rw [A] at V'
  have B : Z K.g h≤(1-K.g)*K.Pow t := by unfold Z; linarith only [V']
  have C : log (Z K.g h)≤log ((1-K.g)*K.Pow t) :=
    strictMonoOn_log.monotoneOn (z_pos K.hg _)
      (mul_pos (sub_pos.mpr K.hg.2) (exp_pos _)) B
  have D : K.ξ*log ((1-K.g)*K.Pow t)=log (Z K.w t) := by
    have E : Z K.w t=(1-K.w)*(1+K.U t) := by
      unfold Z U u₀
      field_simp [(sub_pos.mpr K.hw.2).ne'] <;> ring
    have O : 0<1+K.U t := by linarith [K.U_pos t]
    unfold Pow
    rw [E,log_mul (sub_pos.mpr K.hg.2).ne' (exp_pos _).ne',
      log_mul (sub_pos.mpr K.hw.2).ne' O.ne']
    rw [log_exp,←K.log_normalization,mul_add,←mul_assoc,←mul_assoc,K.ξ_eta,one_mul,one_mul]
  exact (mul_le_mul_of_nonneg_left C K.ξ_pos.le).trans_eq D

theorem channel_every_dual (K : Kernel) (b τ₂ t : ℝ)
    (B : b∈Icc (0:ℝ) 1) (T : τ₂∈Icc (0:ℝ) 1) :
    b*(1-K.a*τ₂)*t-K.ξ*KL b K.g-K.c*b*KL τ₂ K.τ≤log (Z K.w t) := by
  have H := mul_le_mul_of_nonneg_left (bernoulli_Fenchel τ₂ K.τ (-K.a*t/K.c) T K.ht) K.hc.1.le
  have E : K.c*(τ₂*(-K.a*t/K.c)-KL τ₂ K.τ) = -τ₂*K.a*t-K.c*KL τ₂ K.τ := by
    field_simp [K.hc.1.ne'] <;> ring
  rw [E,show Z K.τ (-K.a*t/K.c)=K.Sumτ t by rfl] at H
  have A := mul_le_mul_of_nonneg_left H B.1
  have D := mul_le_mul_of_nonneg_left
    (bernoulli_Fenchel b K.g (K.η*(t+K.c*log (K.Sumτ t))) B K.hg) K.ξ_pos.le
  have F : K.ξ*(b*(K.η*(t+K.c*log (K.Sumτ t)))-KL b K.g)=
      b*(t+K.c*log (K.Sumτ t))-K.ξ*KL b K.g := by
    have v : K.ξ*K.η=1 := K.ξ_eta
    linear_combination (b*(t+K.c*log (K.Sumτ t)))*v
  rw [F] at D
  have S := D.trans (K.channel_log_domination t)
  linarith only [A,S]

private theorem first_endpoint (K : Kernel) : KL 0 K.w=K.ξ*KL 0 K.g := by
  unfold KL
  simp only [zero_mul,zero_add,sub_zero,one_mul,log_one,zero_sub]
  rw [K.hX]
  ring

private theorem second_endpoint (K : Kernel) : KL 1 K.w=K.ξ*KL 1 K.g+K.c*KL 0 K.τ := by
  unfold KL
  simp only [sub_self,sub_zero,zero_mul,zero_add,add_zero,one_mul,log_one,zero_sub]
  rw [K.hC]
  ring

theorem contract (K : Kernel) (b τ₂ : ℝ)
    (B : b∈Icc (0:ℝ) 1) (T : τ₂∈Icc (0:ℝ) 1) :
    KL (b*(1-K.a*τ₂)) K.w≤K.ξ*KL b K.g+K.c*b*KL τ₂ K.τ := by
  have N : 0≤K.a*τ₂ := mul_nonneg K.ha.1.le T.1
  have R : 0<1-K.a*τ₂ := by
    have A := mul_le_of_le_one_right K.ha.1.le T.2
    linarith [K.ha.2]
  have W : b*(1-K.a*τ₂)≤b := mul_le_of_le_one_right B.1 (by linarith)
  rcases eq_or_lt_of_le (mul_nonneg B.1 R.le) with L|L
  · have H : b=0 := (mul_eq_zero.mp L.symm).resolve_right R.ne'
    rw [H]
    simp only [zero_mul,mul_zero,add_zero]
    exact K.first_endpoint.le
  · rcases eq_or_lt_of_le (W.trans B.2) with H|H
    · have E : b=1 := le_antisymm B.2 (H ▸ W)
      have F : K.a*τ₂=0 := by rw [E,one_mul] at H; linarith
      have Z' : τ₂=0 := (mul_eq_zero.mp F).resolve_left K.ha.1.ne'
      rw [E,Z',mul_zero,sub_zero,mul_one,mul_one]
      exact K.second_endpoint.le
    · obtain ⟨t,F⟩ := actual_Fenchel_interior_contact (b*(1-K.a*τ₂)) K.w ⟨L,H⟩ K.hw
      have D := K.channel_every_dual b τ₂ t B T
      rw [← F] at D
      linarith

end FranklV22YZLateActualGibbs.Kernel

namespace FranklV22YZLateActualGibbs
open Real Set
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZLateBinomialEndpoints (w τ bg c0)
open FranklV22YZLatePhysicalBinomialReserve (xi)

theorem original_S28_true_binomial_contraction
    {m a b t : ℝ} (M0 : 0.60≤m) (M1 : m<1)
    (A : a∈Ioo (0:ℝ) (1/2)) (B : b∈Icc (0:ℝ) 1) (T : t∈Icc (0:ℝ) 1) :
    KL (b*(1-a*t)) (w a m) ≤ xi a m*KL b (bg m)+c0 a m*b*KL t (τ m) := by
  exact (actualKernel M0 M1 A).contract b t B T

end FranklV22YZLateActualGibbs
#print axioms FranklV22YZLateActualGibbs.original_S28_true_binomial_contraction
