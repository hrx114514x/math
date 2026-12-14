import Suite.PrattResumeAttachBoundedMain

namespace Pratt
noncomputable section
set_option maxHeartbeats 900000

/-- Exact integer rounding and uniform exponent size, as in the source's
    bounded-first parameter k=floor(δℓ/((j+1)U)). -/
theorem pratt_attach_bounded_k (L U δ : ℝ) (j : ℕ)
    (hU : 1≤U) (hL : 0<L) (hδ : 0<δ)
    (hj : ((j+1:ℕ):ℝ)≤13*U) (hCut : 26*U^2≤δ*L) :
    let k := ⌊δ*L/(((j+1:ℕ):ℝ)*U)⌋₊
    let s := (j+1)*k
    0<k ∧ δ*L/(2*U)≤(s:ℝ) ∧ (s:ℝ)*U≤δ*L ∧ ((s+1:ℕ):ℝ)*U/L≤2*δ := by
  dsimp only
  let a := ((j+1:ℕ):ℝ)
  let x := δ*L/(a*U)
  let k := ⌊x⌋₊
  let s := (j+1)*k
  have hUp : 0<U := by linarith
  have ha : 1≤a := by
    unfold a
    push_cast
    exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hap : 0<a := by linarith
  have hV : 0<a*U := mul_pos hap hUp
  have h2 : 2≤x := by
    unfold x
    apply (le_div_iff₀ hV).mpr
    have H := mul_le_mul_of_nonneg_right hj hUp.le
    change a*U≤13*U*U at H
    nlinarith only [H,hCut]
  have hl : (k:ℝ)≤x := Nat.floor_le (by linarith)
  have hu : x<(k:ℝ)+1 := Nat.lt_floor_add_one x
  have hHalf : x/2≤(k:ℝ) := by linarith only [h2,hu]
  have hk : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith only [hHalf,h2])
  have hx : x*(a*U)=δ*L := (div_mul_cancel₀ _ hV.ne')
  have hsmall : U≤δ*L := by
    have H := mul_le_mul_of_nonneg_right h2 hV.le
    have H' := mul_le_mul_of_nonneg_right ha hUp.le
    linarith only [H,H',hx,hUp]
  have Hlow : δ*L/(2*U)≤(s:ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hUp)).mpr
    have H := mul_le_mul_of_nonneg_right hHalf hV.le
    have Es : (s:ℝ)=a*(k:ℝ) := by unfold s a; push_cast; ring
    rw [div_mul_eq_mul_div,hx] at H
    rw [Es]
    linarith only [H]
  have Hup : (s:ℝ)*U≤δ*L := by
    have H := mul_le_mul_of_nonneg_right hl hV.le
    have Es : (s:ℝ)=a*(k:ℝ) := by unfold s a; push_cast; ring
    rw [hx] at H
    rw [Es]
    nlinarith only [H]
  refine ⟨hk,Hlow,Hup,?_⟩
  apply (div_le_iff₀ hL).mpr
  change ((s+1:ℕ):ℝ)*U≤2*δ*L
  push_cast
  linarith only [Hup,hsmall]

#print axioms pratt_attach_bounded_k
end
end Pratt
