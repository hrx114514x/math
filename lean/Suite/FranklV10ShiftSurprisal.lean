import Suite.FranklV10ShiftLargeTensor

namespace FranklV10ShiftSurprisal
open Real

theorem marked_surprisal_cap {k c n N C p : ℝ} (hk : 0<k) (hc : 0<c) (hN : 0<N)
    (hC : 0<C) (hCN : C≤N) (hp : (k ^ n)⁻¹*(c/(2*k*C))≤p) :
    -log p≤log N+(n+1)*log k+log (2/c) := by
  have hpow : 0<k ^ n := Real.rpow_pos_of_pos hk _
  have hp₀ := (mul_pos (inv_pos.mpr hpow) (div_pos hc (by positivity))).trans_le hp
  have hlog := log_le_log (mul_pos (inv_pos.mpr hpow) (div_pos hc (by positivity))) hp
  have hnc := log_le_log hC hCN
  rw [log_mul (by positivity) (by positivity),log_inv,log_rpow hk,log_div hc.ne' (by positivity),
    log_mul (by positivity : 2*k≠0) hC.ne',log_mul (by norm_num : (2:ℝ)≠0) hk.ne'] at hlog
  rw [log_div (by norm_num : (2:ℝ)≠0) hc.ne']
  linarith only [hlog,hnc]

theorem marked_surprisal_nat_cap {k D : ℕ} {c N C p : ℝ} (hk : 0<k) (hc : 0<c)
    (hN : 0<N) (hC : 0<C) (hCN : C≤N)
    (hp : (1/(k:ℝ)^2)^D*(c/(2*(k:ℝ)*C))≤p) :
    -log p≤log N+((2*(D:ℝ))+1)*log (k:ℝ)+log (2/c) := by
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast hk
  apply marked_surprisal_cap hk₀ hc hN hC hCN
  convert hp using 2
  rw [show 2*(D:ℝ)=(2*D:ℕ) by norm_num,Real.rpow_natCast,one_div,inv_pow,←pow_mul]

end FranklV10ShiftSurprisal
#print axioms FranklV10ShiftSurprisal.marked_surprisal_nat_cap
