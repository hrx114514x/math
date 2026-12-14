import Suite.FKSGroupGainRigidityCoarse

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section

theorem gain_rank_real_increment (k j : ℕ) (hk : 3≤k) (hkj : k≤j) :
    rankFactor j-rankFactor k=((j:ℝ)-k)*(1-1/((j:ℝ)*k)) ∧
      0≤((j:ℝ)-k) ∧ 0≤1/((j:ℝ)*k) ∧ 1/((j:ℝ)*k)≤1/9 := by
  have hK : (3:ℝ)≤k := by exact_mod_cast hk
  have hJ : (k:ℝ)≤j := by exact_mod_cast hkj
  have hK₀ : (0:ℝ)<k := by linarith only [hK]
  have hJ₀ : (0:ℝ)<j := by linarith only [hK,hJ]
  have hProd : 0<(j:ℝ)*k := mul_pos hJ₀ hK₀
  have hProd' := mul_nonneg (show 0≤(j:ℝ)-3 by linarith only [hJ,hK])
    (show 0≤(k:ℝ)-3 by linarith only [hK])
  have hBig : 9≤(j:ℝ)*k := by nlinarith only [hK,hJ,hProd']
  exact ⟨by unfold rankFactor; field_simp [hK₀.ne',hJ₀.ne'] <;> ring,
    sub_nonneg.mpr hJ,div_nonneg one_pos.le hProd.le,
    (div_le_div_iff₀ hProd (by norm_num)).mpr (by linarith only [hBig])⟩

theorem gain_rank_spread_applies (k j : ℕ) (hk : 3≤k) (hkj : k<j) :
    0≤rankFactor j/rankFactor k-1 ∧
      rankFactor j/rankFactor k-1≤2*(k:ℝ)*rankExcess k j := by
  obtain ⟨hDiff,_,_,hInv⟩ := gain_rank_real_increment k j hk hkj.le
  have hK : (3:ℝ)≤k := by exact_mod_cast hk
  have hJ : (k:ℝ)+1≤j := by exact_mod_cast (Nat.succ_le_of_lt hkj)
  have hRK := rankFactor_pos (show 1≤k by omega)
  have hRJ := rankFactor_pos (show 1≤j by omega)
  let Δ := rankFactor j-rankFactor k
  have hΔ : (8/9:ℝ)≤Δ := by
    unfold Δ
    rw [hDiff]
    calc
      (8/9:ℝ)=1*(8/9) := by ring
      _≤((j:ℝ)-k)*(1-1/((j:ℝ)*k)) :=
        mul_le_mul (by linarith only [hJ]) (by linarith only [hInv]) (by norm_num) (by linarith only [hJ])
  have hRK' : rankFactor k≤(k:ℝ) := by
    unfold rankFactor
    have H : (1:ℝ)/(k:ℝ)≤1 := (div_le_one (by linarith only [hK])).mpr (by linarith only [hK])
    linarith only [H]
  have hProd := mul_le_mul_of_nonneg_left hΔ (show 0≤2*(k:ℝ)-1 by linarith only [hK])
  have hRΔ : rankFactor j≤2*(k:ℝ)*Δ := by
    have HH : rankFactor j=rankFactor k+Δ := by unfold Δ; ring
    nlinarith only [hProd,hRK',hK,HH]
  have h1 : rankFactor j/rankFactor k-1=Δ/rankFactor k := by unfold Δ; field_simp [hRK.ne'] <;> ring
  have h2 : rankExcess k j=Δ^2/(rankFactor k*rankFactor j) := by
    unfold Δ rankExcess discount
    field_simp [hRK.ne',hRJ.ne'] <;> ring
  refine ⟨by rw [h1]; exact div_nonneg ((by norm_num : (0:ℝ)≤8/9).trans hΔ) hRK.le,?_⟩
  rw [h1,h2,← mul_div_assoc]
  apply (div_le_div_iff₀ hRK (mul_pos hRK hRJ)).mpr
  have H := mul_le_mul_of_nonneg_left hRΔ (mul_nonneg ((by norm_num : (0:ℝ)≤8/9).trans hΔ) hRK.le)
  nlinarith only [H]

theorem gain_double_rank_excess (k j : ℕ) (hk : 3≤k) (hj : 2*k≤j) :
    1/2≤rankExcess k j := by
  have hK : (3:ℝ)≤k := by exact_mod_cast hk
  have hInv : (1:ℝ)/(k:ℝ)≤1/3 :=
    (div_le_iff₀ (by linarith only [hK])).mpr (by linarith only [hK])
  have H : 2*rankFactor k≤rankFactor (2*k) := by
    have heq : rankFactor (2*k)-2*rankFactor k=1-(3/2)*(1/(k:ℝ)) := by
      unfold rankFactor
      push_cast
      ring
    linarith only [heq,hInv]
  have hKJ : 3≤2*k := by omega
  have ⟨HI,HJ,_,HL⟩ := gain_rank_real_increment (2*k) j hKJ hj
  have hMono : rankFactor (2*k)≤rankFactor j := by
    have G := mul_nonneg HJ (show 0≤1-1/((j:ℝ)*(↑(2*k):ℝ)) by linarith only [HL])
    linarith only [HI,G]
  have hd : 2*rankFactor k≤rankFactor j := H.trans hMono
  have hp := rankFactor_pos (show 1≤k by omega)
  have hq := rankFactor_pos (show 1≤j by omega)
  have hv : (1/2:ℝ)*(rankFactor k*rankFactor j)≤(rankFactor j-rankFactor k)^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hd)
      (show 0≤rankFactor j-rankFactor k/2 by linarith only [hd,hp])
    nlinarith only [hm]
  have hh : rankExcess k j=(rankFactor j-rankFactor k)^2/(rankFactor k*rankFactor j) := by
    unfold rankExcess discount
    field_simp [hp.ne',hq.ne'] <;> ring
  rw [hh]
  exact (le_div_iff₀ (mul_pos hp hq)).mpr hv

#print axioms gain_rank_spread_applies
#print axioms gain_double_rank_excess
end
end FKS
