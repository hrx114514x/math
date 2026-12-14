import Suite.PrattResumeTinyIndexCover

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
theorem pratt_attach_multiplier_bands (L b : ℝ) (hL : 4≤L) (hb : 2≤b)
    (hU : 20000*Real.log 2≤Real.log L) :
    let U := Real.log L
    let Y := ⌊Real.sqrt L⌋₊
    0<Y ∧ 3904*Real.log 2≤Real.log (Y:ℝ) ∧
      U/4≤Real.log (Y:ℝ) ∧ Real.log (Y:ℝ)≤U/2 ∧
    (∃ N : ℕ, prattScale N≤4*b*U ∧ prattScale N≤(16*b)*Real.log (Y:ℝ) ∧
      ∀ m : ℕ,2≤m→Real.log (m:ℝ)≤4*b*U →
        m∈(Finset.range (N+1)).biUnion (fun i=>if i≤N then prattMultiplierIndex i else ∅)) ∧
    ∀ (m : ℕ),2≤m→ b*U<Real.log (m:ℝ) →
      ∃ i, m∈prattMultiplierIndex i ∧ 12≤ i ∧ Real.log (Y:ℝ)≤prattScale i ∧
        prattScale i≤Real.log (m:ℝ) ∧ Real.log (m:ℝ)<2*prattScale i := by
  classical
  dsimp only
  let U := Real.log L
  let Y := ⌊Real.sqrt L⌋₊
  have hLp : 0<L := by linarith
  have hℓ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hUp : 0<U := (mul_pos (by norm_num) hℓ).trans_le hU
  have hs : 2≤Real.sqrt L := (Real.le_sqrt (by norm_num) hLp.le).mpr (by norm_num; exact hL)
  have hsf : Real.sqrt L<(Y:ℝ)+1 := Nat.lt_floor_add_one _
  have hYp' : 0<(Y:ℝ) := by linarith only [hs,hsf]
  have hYp : 0<Y := by exact_mod_cast hYp'
  have hY : U/4≤Real.log (Y:ℝ) := by
    have H : Real.sqrt L/2≤(Y:ℝ) := by linarith only [hs,hsf]
    have H' := Real.log_le_log (by positivity : 0<Real.sqrt L/2) H
    rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt hLp.le] at H'
    change U/2-Real.log 2≤Real.log (Y:ℝ) at H'
    change 20000*Real.log 2≤U at hU
    linarith only [H',hU,hℓ]
  have hY' : 3904*Real.log 2≤Real.log (Y:ℝ) := by change 20000*Real.log 2≤U at hU; linarith only [hY,hU,hℓ]
  have hY'' : Real.log (Y:ℝ)≤U/2 := by
    have HH := Real.log_le_log hYp' (Nat.floor_le (Real.sqrt_nonneg L))
    rwa [Real.log_sqrt hLp.le] at HH
  have hbU : 2*U≤b*U := mul_le_mul_of_nonneg_right hb hUp.le
  have hV : Real.log 2≤4*b*U := by
    change 20000*Real.log 2≤U at hU
    linarith only [hℓ,hbU,hU]
  obtain ⟨N,hN,HC⟩:=pratt_multiplier_finite_cap (4*b*U) hV
  refine ⟨hYp,hY',hY,hY'',⟨N,hN,?_,fun m hm hml=>?_⟩,?_⟩
  · exact hN.trans (by nlinarith only [mul_le_mul_of_nonneg_left hY (show 0≤16*b by linarith)])
  · obtain ⟨i,hi,hmI⟩:=HC m hm hml
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),by rwa [if_pos hi]⟩
  · intro m hm hml
    obtain ⟨i,hmI⟩:=pratt_multiplier_index_cover m hm
    obtain ⟨_,hi₁,hi₂⟩:=prattMultiplierIndex_log_range i m hmI
    have hUi : U<prattScale i := by change b*U<Real.log (m:ℝ) at hml; linarith only [hbU,hml,hi₂]
    have hi₀ : 12≤ i := by
      by_contra! HH
      have HI := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) HH.le) hℓ.le
      change prattScale i≤(2:ℝ)^12*Real.log 2 at HI
      norm_num at HI
      change 20000*Real.log 2≤U at hU
      linarith only [HI,hUi,hU,hℓ]
    exact ⟨i,hmI,hi₀,by linarith only [hY'',hUi,hUp],hi₁,hi₂⟩

#print axioms pratt_attach_multiplier_bands
end
end Pratt
