import Suite.FranklV22YZLateBinomialC0
import Suite.FranklV22YZLateStieltjesFree

namespace FranklV22YZLateActualGibbs
open Real Set
open FranklV22YZLateBinomialEndpoints
open FranklV22YZLateBinomialC0 (actual_c0_strict_lt_arm)
open FranklV22YZLatePhysicalBinomialReserve (xi actual_xi_pointwise_lower)

structure Kernel where
  a : ℝ
  τ : ℝ
  g : ℝ
  w : ℝ
  ξ : ℝ
  c : ℝ
  ha : a∈Ioo (0:ℝ) (1/2)
  ht : τ∈Ioo (0:ℝ) 1
  hg : g∈Ioo (0:ℝ) 1
  hw : w∈Ioo (0:ℝ) 1
  hx : ξ∈Ioo (1/2:ℝ) 1
  hc : c∈Ioo (0:ℝ) a
  hW : w=g*(1-a*τ)
  hX : log (1-w)=ξ*log (1-g)
  hC : log w=ξ*log g+c*log (1-τ)

noncomputable def actualKernel {m a : ℝ} (M0 : 0.60≤m) (M1 : m<1)
    (A : a∈Ioo (0:ℝ) (1/2)) : Kernel := by
  have M : m∈Ioo (0:ℝ) 1 := ⟨by linarith,M1⟩
  have G := bg_range M
  have H := τ_range M
  have W := w_range M A
  refine ⟨a,τ m,bg m,w a m,xi a m,c0 a m,A,H,G,⟨W.1,W.2.trans G.2⟩,?_,
    ⟨c0_positive M A,actual_c0_strict_lt_arm M0 M1 A⟩,rfl,?_,?_⟩
  · have Lo := actual_xi_pointwise_lower M A.1.le A.2.le
    have P : 0<(1-2*a)*m := mul_pos (by linarith [A.2]) M.1
    exact ⟨(show (1/2:ℝ)<(1+(1-2*a)*m)/2 by linarith).trans_le Lo,
      (binomial_xi_strict_upper M A).trans (by linarith [A.1])⟩
  · rw [w_omission_identity M.1,show 1-bg m=m*m by unfold bg; ring]
    unfold xi
    have N : log (m*m)≠0 := by
      rw [log_mul M.1.ne' M.1.ne']
      linarith [log_neg M.1 M.2]
    field_simp [N]
  · unfold c0
    have N : log (1-τ m)≠0 := (log_neg (sub_pos.mpr H.2) (by linarith [H.1])).ne
    field_simp [N]

namespace Kernel

noncomputable def η (K : Kernel) := 1/K.ξ
noncomputable def b (K : Kernel) := K.η-1
noncomputable def u₀ (K : Kernel) := K.w/(1-K.w)
noncomputable def U (K : Kernel) (t : ℝ) := K.u₀*exp t
noncomputable def Pow (K : Kernel) (t : ℝ) := exp (K.η*log (1+K.U t))
noncomputable def expτ (K : Kernel) (t : ℝ) := exp (-K.a*t/K.c)
noncomputable def Sumτ (K : Kernel) (t : ℝ) := 1-K.τ+K.τ*K.expτ t
noncomputable def τt (K : Kernel) (t : ℝ) := K.τ*K.expτ t/K.Sumτ t
noncomputable def L (K : Kernel) (u : ℝ) :=
  FranklV22YZLateStieltjesFree.curve K.b (1+u)
noncomputable def F (K : Kernel) (t : ℝ) :=
  log (((1-K.g)/K.g)*(K.Pow t-1))-K.η*t-K.η*K.c*log (K.Sumτ t)
noncomputable def rawD (K : Kernel) (t : ℝ) :=
  K.η*(K.U t*K.Pow t/((1+K.U t)*(K.Pow t-1))-1+K.a*K.τt t)

theorem η_pos (K : Kernel) : 0<K.η := div_pos (by norm_num) (by linarith [K.hx.1])
theorem b_range (K : Kernel) : K.b∈Ioo (0:ℝ) 1 := by
  have X : 0<K.ξ := by linarith [K.hx.1]
  have O : 1<K.η := by unfold η; exact (lt_div_iff₀ X).2 (by linarith [K.hx.2])
  have T : K.η<2 := by unfold η; exact (div_lt_iff₀ X).2 (by linarith [K.hx.1])
  unfold b
  exact ⟨by linarith,by linarith⟩
theorem u₀_pos (K : Kernel) : 0<K.u₀ := div_pos K.hw.1 (sub_pos.mpr K.hw.2)
theorem U_pos (K : Kernel) (t : ℝ) : 0<K.U t := mul_pos K.u₀_pos (exp_pos _)
theorem Pow_lt (K : Kernel) (t : ℝ) : 1<K.Pow t := by
  calc
    (1:ℝ)=exp 0 := exp_zero.symm
    _ < K.Pow t := exp_lt_exp.mpr (mul_pos K.η_pos (log_pos (by linarith [K.U_pos t])))
theorem Sumτ_pos (K : Kernel) (t : ℝ) : 0<K.Sumτ t :=
  add_pos (sub_pos.mpr K.ht.2) (mul_pos K.ht.1 (exp_pos _))
theorem τt_pos (K : Kernel) (t : ℝ) : 0<K.τt t :=
  div_pos (mul_pos K.ht.1 (exp_pos _)) (K.Sumτ_pos t)

theorem pow_deriv (K : Kernel) (t : ℝ) :
    HasDerivAt K.Pow (K.η*K.U t/(1+K.U t)*K.Pow t) t := by
  have H := (hasDerivAt_exp t).const_mul K.u₀
  have R : 0<1+K.U t := by linarith [K.U_pos t]
  have J := ((((hasDerivAt_const t 1).add H).log R.ne').const_mul K.η).exp
  convert J using 1
  simp only [U,Pow,zero_add]
  ring

theorem sumτ_deriv (K : Kernel) (t : ℝ) :
    HasDerivAt K.Sumτ (-K.a/K.c*K.τ*K.expτ t) t := by
  have H := (((hasDerivAt_id t).const_mul (-K.a)).div_const K.c).exp
  have S := (hasDerivAt_const t (1-K.τ)).add (H.const_mul K.τ)
  convert S using 1
  simp only [expτ,id_eq,zero_add,mul_one]
  ring

theorem actual_F_deriv (K : Kernel) (t : ℝ) : HasDerivAt K.F (K.rawD t) t := by
  have p : 0<(1-K.g)/K.g := div_pos (sub_pos.mpr K.hg.2) K.hg.1
  have q : 0<K.Pow t-1 := sub_pos.mpr (K.Pow_lt t)
  have D := (((K.pow_deriv t).sub (hasDerivAt_const t 1)).const_mul ((1-K.g)/K.g)).log
    (mul_pos p q).ne'
  have E := (hasDerivAt_id t).const_mul K.η
  have N := ((K.sumτ_deriv t).log (K.Sumτ_pos t).ne').const_mul (K.η*K.c)
  convert ((D.sub E).sub N) using 1
  unfold rawD τt
  simp only [sub_zero,mul_one]
  field_simp [p.ne',q.ne',K.hg.1.ne',(sub_pos.mpr K.hg.2).ne',K.hc.1.ne',(K.Sumτ_pos t).ne',
    (show 1+K.U t≠0 by linarith [K.U_pos t])]
  ring

end Kernel
end FranklV22YZLateActualGibbs
#print axioms FranklV22YZLateActualGibbs.Kernel.actual_F_deriv
