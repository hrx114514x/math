import Suite.PrattResumeAttachBoundedK

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

/-- All attachment continuation lengths can be put into one negligible
    exceptional set with the advertised exponential scale. -/
theorem pratt_attach_exception_union (Q L U δ : ℝ) (J : Finset ℕ)
    (Bad : ℕ→Finset ℕ) (s : ℕ→ℕ)
    (hQ : 0≤Q) (hU : 1≤U) (hCut : 52*U^2≤δ*L)
    (hJ : (J.card:ℝ)≤13*U)
    (hSize : ∀ j∈J,δ*L/(2*U)≤(s j:ℝ))
    (hBad : ∀ j∈J, ((Bad j).card:ℝ)≤2*Q*Real.exp (-2*(s j:ℝ))) :
    ((J.biUnion Bad).card:ℝ)≤Q*Real.exp (-δ*L/(2*U)) := by
  classical
  let B := δ*L/(2*U)
  have hU0 : 0<U := by linarith
  have hB : 26*U≤B := by
    unfold B
    apply (le_div_iff₀ (mul_pos (by norm_num) hU0)).mpr
    convert hCut using 1 <;> ring
  have hFactor : 2*(J.card:ℝ)≤Real.exp B := by
    have H := Real.add_one_le_exp B
    linarith only [H,hB,hJ]
  have hCard : ((J.biUnion Bad).card:ℝ)≤∑ j∈J,((Bad j).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  calc
    _ ≤ ∑ j∈J,((Bad j).card:ℝ) := hCard
    _ ≤ ∑ _j∈J,2*Q*Real.exp (-2*B) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hBad j hj).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by have H := hSize j hj; change B≤_ at H; linarith only [H])) (by positivity))
    _ = (2*(J.card:ℝ))*Q*Real.exp (-2*B) := by simp; ring
    _ ≤ Real.exp B*Q*Real.exp (-2*B) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor hQ) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_comm (Real.exp B) Q,mul_assoc,←Real.exp_add]
      unfold B
      congr 2
      ring

#print axioms pratt_attach_exception_union
end
end Pratt
