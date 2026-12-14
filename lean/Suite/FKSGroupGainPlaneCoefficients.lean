import Suite.FKSSamplingPlaneScales
import Suite.FKSGroupGainReducedExactSampler

namespace FKS
noncomputable section
set_option maxHeartbeats 2400000

def gainRankCoefficient (k : ℕ) : ℝ :=
  (1+(1/10^28)/(k:ℝ)^3)*discount k

theorem gain_rank_coefficient_nonnegative {k : ℕ} (hk : 1≤k) :
    0≤gainRankCoefficient k := by
  unfold gainRankCoefficient
  exact mul_nonneg (by positivity) (sampling_discount_nonneg hk)

theorem gain_rank_coefficient_antitone {k j : ℕ} (hk : 1≤k) (hj : k≤j) :
    gainRankCoefficient j≤gainRankCoefficient k := by
  have hK : (0:ℝ)<k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hCast : (k:ℝ)≤j := by exact_mod_cast hj
  have hJ : (0:ℝ)<j := hK.trans_le hCast
  have hP := pow_le_pow_left₀ hK.le hCast 3
  have H := div_le_div_of_nonneg_left (show (0:ℝ)≤1/10^28 by norm_num) (pow_pos hK 3) hP
  unfold gainRankCoefficient
  exact mul_le_mul (add_le_add_left H 1) (sampling_discount_le hk hj)
    (sampling_discount_nonneg (hk.trans hj)) (by positivity)

theorem gain_rank_coefficient_above_next {k : ℕ} (hk : 2≤k) :
    gainRankCoefficient (k+1)≤discount k-1/(2*(k:ℝ)^2) := by
  let a := rankFactor k
  let b := rankFactor (k+1)
  let r : ℝ := k
  have hr : 2≤r := by unfold r; exact_mod_cast hk
  have hr0 : 0<r := by linarith only [hr]
  have ha : 0<a := rankFactor_pos (by omega)
  have hb : 0<b := rankFactor_pos (by omega)
  have HA : a≤r := sampling_rankFactor_le_rank hk
  have HB : b≤r+1 := by
    have H := sampling_rankFactor_le_rank (show 2≤k+1 by omega)
    simpa [b,r] using H
  have Hprod : a*b≤(3/2)*r^2 := by
    have HR : r+1≤(3/2)*r := by linarith only [hr]
    exact (mul_le_mul HA (HB.trans HR) hb.le hr0.le).trans_eq (by ring)
  have Hδ : b-a=1-1/(r*(r+1)) := by
    unfold a b rankFactor
    rw [Nat.cast_add,Nat.cast_one]
    change r+1-1+1/(r+1)-(r-1+1/r)=_
    field_simp [hr0.ne',show r+1≠0 by linarith only [hr]]
    <;> ring
  have hrp : 0<r*(r+1) := mul_pos hr0 (by linarith only [hr])
  have Hδ' : (5/6:ℝ)≤b-a := by
    rw [Hδ]
    have H : 1/(r*(r+1))≤1/6 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have H := mul_le_mul hr (show 3≤r+1 by linarith only [hr]) (by norm_num) hr0.le
      norm_num at H
      exact H
    linarith only [H]
  have Hgap : (5/9:ℝ)/r^2 ≤ discount k-discount (k+1) := by
    have HE : (1:ℝ)/a-1/b=(b-a)/(a*b) := by field_simp [ha.ne',hb.ne'] <;> ring
    change _≤1/a-1/b
    rw [HE]
    apply (div_le_div_iff₀ (sq_pos_of_pos hr0) (mul_pos ha hb)).mpr
    have H1 := mul_le_mul_of_nonneg_left Hprod (show (0:ℝ)≤5/9 by norm_num)
    have H2 := mul_le_mul_of_nonneg_right Hδ' (sq_nonneg r)
    linarith only [H1,H2]
  have Hg : discount (k+1)≤1 := (sampling_discount_le (by decide : 1≤1) (by omega : 1≤k+1)).trans
      (by norm_num [discount,rankFactor])
  have Hp : r^2≤(r+1)^3 := by
    have H1 : r≤r+1 := by linarith
    have H2 := pow_le_pow_left₀ hr0.le H1 2
    have H3 := mul_le_mul_of_nonneg_left (show (1:ℝ)≤r+1 by linarith only [hr]) (sq_nonneg (r+1))
    nlinarith only [H2,H3]
  have h0 : 0≤(1/10^28:ℝ)/(r+1)^3 := by positivity
  have Hsmall : (1/10^28:ℝ)/(r+1)^3*discount (k+1)≤(1/18:ℝ)/r^2 := by
    calc
      _≤(1/10^28:ℝ)/(r+1)^3 := mul_le_of_le_one_right h0 Hg
      _≤(1/18:ℝ)/r^2 :=
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hr0) Hp).trans
          (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r))
  unfold gainRankCoefficient
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  change discount (k+1)+(1/10^28)/(r+1)^3*discount (k+1)≤discount k-1/(2*r^2)
  have HE : (1:ℝ)/(2*r^2)=(1/2:ℝ)/r^2 := by ring
  rw [HE]
  have HF : (5/9:ℝ)/r^2-(1/18:ℝ)/r^2=(1/2:ℝ)/r^2 := by ring
  linarith only [Hsmall,Hgap,HF]

#print axioms gain_rank_coefficient_antitone
#print axioms gain_rank_coefficient_above_next
end
end FKS
