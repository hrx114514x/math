import Suite.MatroidV22PrivateCliqueSlackActual

namespace MatroidBounds
noncomputable section

/-- Explicit asymptotic interpretation of the verified §3 loss and a
uniform size threshold at which the retained mass is positive. -/
theorem private_near_clique_bigO_constants
    (d W η : ℝ) (hd : 1≤d) (hη : 0≤η ∧ η≤1/100) (hW : W=d-η) :
    4*((d+1)/d)*(W*η+1)+12300 ≤ 8*(d+1)*η+12308 ∧
      (14000≤d → 0 < W-(4*((d+1)/d)*(W*η+1)+12300)) := by
  have hd0 : 0<d := by linarith
  have hRat : (d+1)/d≤2 := (div_le_iff₀ hd0).mpr (by linarith)
  have hW0 : 0≤W := by linarith only [hd,hW,hη.2]
  have hProd : 0≤W*η+1 := add_nonneg (mul_nonneg hW0 hη.1) (by norm_num)
  have hComp := mul_le_mul_of_nonneg_right (show W≤d+1 by linarith [hη.1]) hη.1
  have hS := mul_le_mul_of_nonneg_right hRat hProd
  have hFinal : 4*((d+1)/d)*(W*η+1)+12300 ≤ 8*(d+1)*η+12308 := by
    linarith only [hS,hComp]
  refine ⟨hFinal,fun hD => ?_⟩
  have hEta := mul_le_mul_of_nonneg_left hη.2 (show 0≤8*(d+1) by positivity)
  linarith only [hFinal,hEta,hD,hW,hη.2]

#print axioms private_near_clique_bigO_constants
end
end MatroidBounds
