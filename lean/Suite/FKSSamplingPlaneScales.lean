import Suite.FKSSamplingPlaneSlack

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingEps (n : ℕ) : ℝ := 1/(1000*(n:ℝ)^8)

theorem samplingEps_small (n : ℕ) (hn : 2≤n) :
    0<samplingEps n ∧ samplingEps n≤1/12 := by
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith only [hn2]
  have hnD : 0<1000*(n:ℝ)^8 := by positivity
  have hN : 1≤(n:ℝ)^8 := one_le_pow₀ (by linarith only [hn2])
  unfold samplingEps
  exact ⟨one_div_pos.mpr hnD,(div_le_div_iff₀ hnD (by norm_num)).mpr
    (by nlinarith only [hN])⟩

theorem samplingEps_plane_scale {k n : ℕ} (hk : 2≤k) (hn : k≤n) :
    (k:ℝ)*(31*(k:ℝ)^3*samplingEps n)<1/(2*(k:ℝ)^2) ∧
    31*(k:ℝ)^3*samplingEps n<1/(k:ℝ) := by
  have hk2 : (2:ℝ)≤k := by exact_mod_cast hk
  have hN : (k:ℝ)≤n := by exact_mod_cast hn
  have hK : 0<(k:ℝ) := by linarith only [hk2]
  have hNp : 0<(n:ℝ) := hK.trans_le hN
  have hPow : (k:ℝ)^6≤(n:ℝ)^8 := by
    have Hn2 : 1≤(n:ℝ)^2 := one_le_pow₀ (by linarith only [hN,hk2])
    calc
      _ ≤ (n:ℝ)^6 := pow_le_pow_left₀ hK.le hN 6
      _ ≤ (n:ℝ)^6*(n:ℝ)^2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left Hn2 (by positivity : 0≤(n:ℝ)^6)
      _ = _ := by ring
  have HD : 0<1000*(n:ℝ)^8 := by positivity
  have HE : 0<2*(k:ℝ)^2 := by positivity
  have H1 : (k:ℝ)*(31*(k:ℝ)^3*samplingEps n)<1/(2*(k:ℝ)^2) := by
    rw [show (k:ℝ)*(31*(k:ℝ)^3*samplingEps n)=(31*(k:ℝ)^4)/(1000*(n:ℝ)^8) by
      unfold samplingEps
      ring]
    apply (div_lt_div_iff₀ HD HE).mpr
    have h8 : 0<(n:ℝ)^8 := by positivity
    nlinarith only [hPow,h8]
  have HK' : (1:ℝ)/(2*(k:ℝ)^2)≤1 := (div_le_iff₀ HE).mpr (by nlinarith only [hk2,sq_nonneg ((k:ℝ)-2)])
  refine ⟨H1,?_⟩
  apply (lt_of_mul_lt_mul_left _ hK.le)
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hK.ne']
  exact H1.trans_le HK'

theorem sampling_rankFactor_le_rank {k : ℕ} (hk : 2≤k) : rankFactor k≤(k:ℝ) := by
  have hK : (2:ℝ)≤k := by exact_mod_cast hk
  have hKp : (0:ℝ)<k := by linarith only [hK]
  have H : (1:ℝ)/(k:ℝ)≤1 := (div_le_iff₀ hKp).mpr (by linarith only [hK])
  unfold rankFactor
  linarith only [H]

/-- At the manuscript's arithmetic epsilon, the total unused capacity
    kβ is strictly below the target marginal of every plane line. -/
theorem actual_plane_leak_below_each_line (ed : E→Finset V) (x : E→ℝ) (k n : ℕ)
    (hx : Feasible ed x) (P : SupportedPlane ed (fun _ => 1/(k:ℝ))) (hK : P.k=k)
    (hn : k≤n) (hB0 : 0≤rankFactor k-∑ e,x e)
    (hB : rankFactor k-∑ e,x e≤31*(k:ℝ)^3*samplingEps n) (e : E) :
    (k:ℝ)*(rankFactor k-∑ e,x e)<edgeMass ed x e := by
  let β := rankFactor k-∑ e,x e
  have hk : 2≤k := hK ▸ P.two_le
  have hK2 : (2:ℝ)≤k := by exact_mod_cast hk
  have hKp : (0:ℝ)<k := by linarith only [hK2]
  have HD : 0<2*(k:ℝ)^2 := by positivity
  have HE : 0<2*(k:ℝ) := by positivity
  have S := (samplingEps_plane_scale hk hn).1
  have h1 : (k:ℝ)*β<1/(2*(k:ℝ)^2) :=
    (mul_le_mul_of_nonneg_left hB hKp.le).trans_lt S
  have h2 : β<1/(2*(k:ℝ)) := by
    have hL : β≤(k:ℝ)*β := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith only [hK2] : (1:ℝ)≤k) hB0
    have hD : (1:ℝ)/(2*(k:ℝ)^2)≤1/(2*(k:ℝ)) :=
      one_div_le_one_div_of_le HE (by nlinarith only [hK2,sq_nonneg ((k:ℝ)-2)])
    exact (hL.trans_lt h1).trans_le hD
  have he := (actual_plane_each_line_near_uniform ed x k P hK hx e).1
  have hE : (ed e).card=k := (P.rank_exact e).trans hK
  have hXe : 1/(2*(k:ℝ))≤x e := by
    have HQ : (1:ℝ)/(k:ℝ)=2*(1/(2*(k:ℝ))) := by field_simp <;> ring
    rw [HQ] at he
    linarith only [h2,he]
  have hd : (1:ℝ)/(k:ℝ)≤discount k :=
    one_div_le_one_div_of_le (rankFactor_pos (by omega)) (sampling_rankFactor_le_rank hk)
  have Hm : (1:ℝ)/(2*(k:ℝ)^2)≤edgeMass ed x e := by
    rw [edgeMass,hE,show (1:ℝ)/(2*(k:ℝ)^2)=(1/(k:ℝ))*(1/(2*(k:ℝ))) by ring]
    exact mul_le_mul hd hXe (by positivity) (div_nonneg zero_le_one (rankFactor_pos (by omega)).le)
  exact h1.trans_le Hm

#print axioms actual_plane_leak_below_each_line
end
end FKS
