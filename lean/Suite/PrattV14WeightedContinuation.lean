import Suite.PrattContraction

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {α : Type*} [Fintype α]

theorem blockMass_le_supersolution (K : α → α → ℝ) (F : α → ℝ)
    (hK : ∀ q r, 0 ≤ K q r) (hF : ∀ q, 0 ≤ F q)
    (hS : ∀ q, 1 + ∑ r,K q r*F r ≤ F q) (n : ℕ) (q : α) :
    blockMass K n q ≤ F q := by
  induction n generalizing q with
  | zero =>
      change (1:ℝ) ≤ F q
      exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun r _ => mul_nonneg (hK q r) (hF r)))).trans (hS q)
  | succ n ih =>
      rw [blockMass]
      apply le_trans _ (hS q)
      exact add_le_add_left (Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (ih r) (hK q r))) 1

/-- The finite algebra of the low/high retuning step in critical.tex.
    A high state never returns low. Low rows contract only after tilting
    by a positive log-ratio; crossing rows have a possibly larger bound.
    The explicit low-start bound has at most one crossing factor and
    is uniform in the number of blocks. -/
theorem blockMass_two_tilts (K J : α → α → ℝ) (low : α → Prop) [DecidablePred low]
    (T : α → ℝ) (L C θ ρ : ℝ)
    (hK : ∀ q r, 0 ≤ K q r)
    (hT : ∀ q, 0 < T q) (hTL : ∀ q, low q → T q ≤ L)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hJ : ∀ q, low q → (∑ r ∈ Finset.univ.filter low,J q r) ≤ θ)
    (hTilt : ∀ q r, low q → low r → K q r = J q r*T r/T q)
    (hCross : ∀ q, low q → (∑ r ∈ Finset.univ.filter (fun r => ¬low r), K q r) ≤ C)
    (hNoBack : ∀ q r, ¬low q → low r → K q r=0)
    (hHigh : ∀ q, ¬low q → (∑ r ∈ Finset.univ.filter (fun r => ¬low r),K q r) ≤ ρ)
    (n : ℕ) (q : α) :
    blockMass K n q ≤
      if low q then (L/T q)*(1+C/(1-ρ))/(1-θ) else 1/(1-ρ) := by
  classical
  let H := (1:ℝ)/(1-ρ)
  let Q := L*(1+C*H)/(1-θ)
  let F (q : α) := if low q then Q/T q else H
  have hθ' : 0 < 1-θ := sub_pos.mpr hθ
  have hρ' : 0 < 1-ρ := sub_pos.mpr hρ
  have hH : 0 ≤ H := div_nonneg zero_le_one hρ'.le
  have h1CH : 0 ≤ 1+C*H := add_nonneg zero_le_one (mul_nonneg hC hH)
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg hL.le h1CH) hθ'.le
  have hf (q : α) : 0 ≤ F q := by
    by_cases Hq : low q
    · simp only [F,if_pos Hq]; exact div_nonneg hQ (hT q).le
    · simp [F,Hq,hH]
  have hS (q : α) : 1 + ∑ r,K q r*F r ≤ F q := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) low]
    have hHighF : (∑ r ∈ Finset.univ.filter (fun r => ¬low r),K q r*F r) =
        (∑ r ∈ Finset.univ.filter (fun r => ¬low r),K q r)*H := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun r hr => by simp [F,(Finset.mem_filter.mp hr).2])
    rw [hHighF]
    by_cases Hq : low q
    · have hLowF : (∑ r ∈ Finset.univ.filter low,K q r*F r) =
          (∑ r ∈ Finset.univ.filter low,J q r)*(Q/T q) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r hr
        have Hr := (Finset.mem_filter.mp hr).2
        rw [hTilt q r Hq Hr,show F r = Q/T r from if_pos Hr]
        field_simp [(hT q).ne',(hT r).ne'] <;> ring
      have Hcross := mul_le_mul_of_nonneg_right (hCross q Hq) hH
      have Hlow := mul_le_mul_of_nonneg_right (hJ q Hq) (div_nonneg hQ (hT q).le)
      have HT : T q * (1+C*H) ≤ L*(1+C*H) :=
        mul_le_mul_of_nonneg_right (hTL q Hq) h1CH
      have H1 : 1+C*H ≤ (Q/T q)*(1-θ) := by
        rw [show Q/T q*(1-θ) = (L*(1+C*H))/T q from by
          dsimp only [Q]; field_simp [(hT q).ne',hθ'.ne'] <;> ring]
        exact (le_div_iff₀ (hT q)).mpr (by simpa only [mul_comm] using HT)
      rw [hLowF,show F q=Q/T q from if_pos Hq]
      linarith only [Hcross,Hlow,H1]
    · have hLowF : (∑ r ∈ Finset.univ.filter low,K q r*F r)=0 := by
        exact Finset.sum_eq_zero (fun r hr => by simp [hNoBack q r Hq (Finset.mem_filter.mp hr).2])
      rw [hLowF,show F q=H from if_neg Hq]
      have hrow := mul_le_mul_of_nonneg_right (hHigh q Hq) hH
      have hNorm : 1+ρ*H=H := by
        dsimp only [H]
        field_simp [hρ'.ne'] <;> ring
      linarith only [hrow,hNorm]
  have HB := blockMass_le_supersolution K F hK hf hS n q
  by_cases Hq : low q
  · have hconst : Q/T q = (L/T q)*(1+C/(1-ρ))/(1-θ) := by
      dsimp only [Q,H]
      ring
    simpa only [F,if_pos Hq,hconst] using HB
  · simpa only [F,if_neg Hq,H] using HB

#print axioms blockMass_le_supersolution
#print axioms blockMass_two_tilts
end
end Pratt
