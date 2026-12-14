import Mathlib.Tactic.FieldSimp
import Suite.MatroidV10PrivateHeavyBudget

namespace MatroidBounds
noncomputable section

/-- Finish the exact near-clique bound after the manuscript's actual
pair-counting bound; in fact the overlap term yields an extra (M/d)
credit. This theorem records the algebra only. -/
theorem private_near_clique_slack_from_pair_count
    (d k W η Sq M Λ : ℝ) (hd : 0<d) (hk : k=d+1) (hW : W=d-η)
    (hSlack : Λ=k*W-W^2-d*Sq-M)
    (hCount : W^2/d-d*Sq+M/d≤M+k/d) :
    Λ≤(k/d)*(W*η+1)-M/d := by
  have hMul := mul_le_mul_of_nonneg_right hCount hd.le
  have hCn : W^2-d*(d*Sq)+M≤d*M+k := by
    calc
      _ = (W^2/d-d*Sq+M/d)*d := by field_simp [hd.ne'] <;> ring
      _ ≤ (M+k/d)*d := hMul
      _ = _ := by field_simp [hd.ne'] <;> ring
  have hGeom : ((k/d)*(W*η+1)-M/d)*d = k*(W*η+1)-M := by field_simp [hd.ne'] <;> ring
  apply le_of_mul_le_mul_right _ hd
  rw [hGeom]
  calc
    Λ*d = k*(W*η+1)-M + (W^2-d*(d*Sq)+M-(d*M+k)) := by
      rw [hSlack,hW,hk]
      ring
    _ ≤ _ := by linarith only [hCn]

#print axioms private_near_clique_slack_from_pair_count
end
end MatroidBounds
