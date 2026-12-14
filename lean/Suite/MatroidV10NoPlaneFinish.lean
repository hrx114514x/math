import Suite.MatroidV10RigidityNoSmall

namespace MatroidBounds
set_option maxHeartbeats 0

/-- Explicit terminal coefficient for the general no-projective-plane case. -/
theorem no_plane_general_finish (k X D V P τ T charge deficits : ℝ)
    (hk : 4≤k) (hX : 0<X) (hV : 0≤V) (hP0 : 0≤P) (hP : X-2*D≤P)
    (hGap : (k-1+1/k-τ)*X=(k-1)/k^2*(D+V)+T)
    (hd : P/(2*k-3)≤deficits)
    (hMain : (τ-(k-1))*P+deficits≤charge) (hCharge : charge≤2*T) :
    τ≤k-1+1/(2*k)+1/(2*k^2) := by
  have hk0 : 0<k := by linarith
  have hK : 0<2*k-3 := by linarith
  have hWeight : (X-P)/2≤D+V := by linarith only [hP,hV]
  have hW := mul_le_mul_of_nonneg_left hWeight (show 0≤(k-1)/k^2 from div_nonneg (by linarith) (sq_nonneg k))
  have hGain : (k-1)/k^2≤1/k := by
    apply (div_le_iff₀ (show 0<k^2 by positivity)).mpr
    have h : 1/k*k^2=k := by field_simp [hk0.ne'] <;> ring
    rw [h]; linarith
  have hLower : 1/(2*k)≤1/(2*k-3) :=
    one_div_le_one_div_of_le hK (by linarith)
  have hCoef : (k-1)/k^2-1/(2*k-3)≤1/(2*k) := by
    have h1 : 1/k=2*(1/(2*k)) := by field_simp [hk0.ne']
    linarith only [hGain,hLower,h1]
  have hPartA := mul_le_mul_of_nonneg_right hCoef hP0
  have hFirst : (τ-(k-1))*(2*X+P) ≤
      (1/k+1/k^2)*X+((k-1)/k^2-1/(2*k-3))*P := by
    have heq : 2*(1/k)-(k-1)/k^2=1/k+1/k^2 := by field_simp [hk0.ne']; ring
    rw [← heq]
    simp only [div_eq_mul_inv] at *
    nlinarith only [hW,hGap,hd,hMain,hCharge]
  have hSecond : (1/k+1/k^2)*X+((k-1)/k^2-1/(2*k-3))*P ≤
      (1/(2*k)+1/(2*k^2))*(2*X+P) := by
    have hn : 0≤(1/(2*k^2))*P := by positivity
    have heq : (1/(2*k)+1/(2*k^2))*(2*X+P) =
        (1/k+1/k^2)*X+(1/(2*k))*P+(1/(2*k^2))*P := by field_simp [hk0.ne']; ring
    rw [heq]
    linarith only [hPartA,hn]
  exact (sub_le_iff_le_add.mp (le_of_mul_le_mul_right (hFirst.trans hSecond)
    (show 0<2*X+P by linarith only [hX,hP0]))).trans_eq (by ring)

#print axioms no_plane_general_finish
end MatroidBounds
