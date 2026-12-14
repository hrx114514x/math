import Suite.MatroidBounds

namespace MatroidBounds
set_option maxHeartbeats 0

/-- At equality the sparse pressure estimates force all losses to vanish.
    This is the exact terminal arithmetic of Corollary 4, not a proof of the
    still separate representative/assignment hypotheses. -/
theorem sparse_equality_loss_zero (k b R D : ℝ)
    (hk : 10^10≤k) (hb0 : 0≤b) (hR : 0≤R) (hD : 0≤D)
    (hb : b≤10^6/k*(R+D))
    (hEnd : 0≤b-(6/100)*R-(5/1000)*D) :
    b=0 ∧ R=0 ∧ D=0 := by
  have hk0 : 0<k := by linarith
  have hh : (10^6:ℝ)/k≤1/10000 :=
    (div_le_iff₀ hk0).mpr (by linarith only [hk])
  have hLess := mul_le_mul_of_nonneg_right hh (add_nonneg hR hD)
  exact ⟨by linarith only [hLess,hb,hEnd,hR,hD,hb0],
    by linarith only [hLess,hb,hEnd,hR,hD],
    by linarith only [hLess,hb,hEnd,hR,hD]⟩

/-- Corollary 5's stronger pressure inequality from its altered count. -/
theorem sparse_no_plane_strengthened_count (k b R D : ℝ)
    (hk : 10^10≤k) (hb : 0≤b) (hR : 0≤R) (hD : 0≤D)
    (hCount : 3*(k/1000)*(b-R/(k/1000))≤2*b+1007*R+1500*D) :
    b≤10^6/k*(R+D) := by
  have hp : 0<k := by linarith
  have hbQ : (k/1000)*(R/(k/1000))=R := by field_simp [hp.ne'] <;> ring
  have he : 3*(k/1000)*(b-R/(k/1000))=3*(k/1000)*b-3*R := by
    rw [mul_sub, mul_assoc (3:ℝ) (k/1000) (R/(k/1000)), hbQ]
  rw [he] at hCount
  have hC := mul_le_mul_of_nonneg_right (show k/500≤3*(k/1000)-2 by linarith only [hk]) hb
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  nlinarith only [hCount,hC,hR,hD]

/-- Exact sparse no-plane terminal bound once actual global assignment
    and pressure charges have been established. -/
theorem sparse_no_plane_terminal (k τ X b R D : ℝ)
    (hk : 10^10≤k) (hX : 0<X) (hb0 : 0≤b) (hR : 0≤R) (hD : 0≤D)
    (hb : b≤10^6/k*(R+D))
    (hLoss : (4/1000)*(R+D)≤(k-1-τ)*X)
    (hPlane : (X-b)/(2*k-3)≤D) :
    τ≤k-1-1/(1000*k) := by
  have hp : 0<k := by linarith
  have hn : 0<2*k-3 := by linarith
  have hG : (1/(1000*k))*X≤(4/1000)*(R+D) := by
    by_cases h : b≤X/2
    · have hP := (div_le_iff₀ hn).mp hPlane
      have hD' : X≤4*k*D := by nlinarith only [h,hP,hD]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0<1000*k by positivity)).mpr
      have hLe := mul_le_mul_of_nonneg_left hR (show 0≤4*k by positivity)
      nlinarith only [hD',hLe]
    · have hh : X/2<10^6/k*(R+D) := (lt_of_not_ge h).trans_le hb
      have hD' : k*X≤2*10^6*(R+D) := by
        have ht := mul_le_mul_of_nonneg_right hh.le hp.le
        have hh' : 10^6/k*(R+D)*k=10^6*(R+D) := by field_simp [hp.ne']
        rw [hh'] at ht
        nlinarith only [ht]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0<1000*k by positivity)).mpr
      have hXK : X≤k*X := by nlinarith only [hk,hX]
      have hCoef := mul_le_mul_of_nonneg_right (show (2:ℝ)*10^6≤4*k by linarith only [hk])
        (add_nonneg hR hD)
      nlinarith only [hD',hXK,hCoef]
  have h := le_of_mul_le_mul_right (hG.trans hLoss) hX
  linarith only [h]

#print axioms sparse_equality_loss_zero
#print axioms sparse_no_plane_strengthened_count
#print axioms sparse_no_plane_terminal
end MatroidBounds
