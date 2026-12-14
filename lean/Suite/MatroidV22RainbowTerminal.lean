import Suite.MatroidV22RainbowSignedLedger

open scoped BigOperators
namespace MatroidBounds
noncomputable section

/-- The explicit 1% terminal budget. With k≥1000 the early author's
asymptotic O(k⁻²) can be replaced by the uniform constant 7000. -/
theorem sparse_rainbow_terminal_bound
    (k τ X p D b u : ℝ) (hk : 1000≤k) (hX : 0<X)
    (hp : 0≤p) (hD : 0≤D) (hb : 0≤b)
    (hpB : p≤1000*X/k^2) (hDB : D≤4*X/k) (hbB : b≤k*p)
    (hu : u=(D+b)/(k-4*(k/100)))
    (h : (τ-(k-1))*X≤p+p/(k-2)+(k-1)/(k-2)*u) :
    τ≤k-1+7000/k^2 := by
  have hk0 : 0<k := by linarith
  have hd0 : 0<k-2 := by linarith
  have hhalf : k/2≤k-4*(k/100) := by linarith
  have hDen : 0<k-4*(k/100) := by linarith
  have h1 : p/(k-2)≤p := (div_le_iff₀ hd0).mpr (by
    have hh := mul_le_mul_of_nonneg_left (show (1:ℝ)≤k-2 by linarith) hp
    simpa using hh)
  have ha : (k-1)/(k-2)≤2 := (div_le_iff₀ hd0).mpr (by linarith)
  have hu0 : 0≤u := by rw [hu]; positivity
  have hb' : b≤1000*X/k := hbB.trans (by
    have hh := mul_le_mul_of_nonneg_left hpB hk0.le
    exact hh.trans_eq (by field_simp [hk0.ne'] <;> ring))
  have ht : D+b≤1004*X/k := (add_le_add hDB hb').trans_eq (by ring)
  have hU : u≤2008*X/k^2 := by
    rw [hu]
    calc
      _ ≤ (D+b)/(k/2) := div_le_div_of_nonneg_left (add_nonneg hD hb) (by positivity) hhalf
      _ ≤ (1004*X/k)/(k/2) := div_le_div_of_nonneg_right ht (by positivity)
      _ = _ := by field_simp [hk0.ne'] <;> ring
  have hTerm : (k-1)/(k-2)*u≤4016*X/k^2 := (mul_le_mul_of_nonneg_right ha hu0).trans
    ((mul_le_mul_of_nonneg_left hU (by norm_num)).trans_eq (by ring))
  have hR : (τ-(k-1))*X≤7000*X/k^2 := by
    have hnon : 0≤X/k^2 := by positivity
    have hB : 6016*(X/k^2)≤7000*(X/k^2) := mul_le_mul_of_nonneg_right (by norm_num) hnon
    have hE1 : 1000*X/k^2=1000*(X/k^2) := by ring
    have hE2 : 4016*X/k^2=4016*(X/k^2) := by ring
    have hE3 : 7000*X/k^2=7000*(X/k^2) := by ring
    linarith only [h,h1,hpB,hTerm,hB,hE1,hE2,hE3]
  have hh : τ-(k-1)≤7000/k^2 := by
    apply le_of_mul_le_mul_right _ hX
    exact hR.trans_eq (by ring)
  linarith

#print axioms sparse_rainbow_terminal_bound
end
end MatroidBounds
