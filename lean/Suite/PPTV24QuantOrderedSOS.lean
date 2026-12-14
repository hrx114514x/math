import Suite.PPTV24QuantGlobalError
namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem quant_re_mul_star_symmetric (a b : ℂ) : (a*star b).re=(b*star a).re := by
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem quant_source_ordered_loss_bound
    (o : Q→ℕ) (oi : Function.Injective o) (S : Q→ℂ)
    (diag : Q→ℝ) (cross : Q→Q→ℝ) (C A B : ℝ)
    (hd : ∀ p,(S p*star (S p)).re-C*A*B≤diag p)
    (hc : ∀ p q,o p<o q → 2*(S p*star (S q)).re-2*C*A*B≤cross p q) :
    -((Fintype.card Q:ℝ)^2*C)*A*B ≤
      (∑ p,diag p)+∑ p,∑ q,if o p<o q then cross p q else 0 := by
  classical
  let F (p q : Q) :=
    (if p=q then diag p else 0)+
    (if o p<o q then cross p q/2 else 0)+(if o q<o p then cross q p/2 else 0)
  have hl (p q : Q) : (S p*star (S q)).re-C*A*B≤F p q := by
    by_cases e : p=q
    · subst q
      simpa [F] using hd p
    · rcases lt_or_gt_of_ne (fun h=>e (oi h)) with h|h
      · have Bnd := hc p q h
        simp only [F,if_neg e,if_pos h,if_neg (not_lt_of_ge h.le),zero_add,add_zero]
        linarith
      · have Bnd := hc q p h
        rw [quant_re_mul_star_symmetric _ _] at Bnd
        simp only [F,if_neg e,if_pos h,if_neg (not_lt_of_ge h.le),zero_add,add_zero]
        linarith
  have core := quant_global_from_local_cross F S A B (fun _ _=>C) hl
  have e : (∑ p,∑ q,F p q)=
      (∑ p,diag p)+∑ p,∑ q,if o p<o q then cross p q else 0 := by
    have d (p : Q) : (∑ q,if p=q then diag p else 0)=diag p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro a _ ne; simp [Ne.symm ne]
      · simp
    have sw : (∑ p,∑ q,if o q<o p then cross q p/2 else 0)=
        ∑ p,∑ q,if o p<o q then cross p q/2 else 0 := Finset.sum_comm
    have halfE : (∑ p,∑ q,if o p<o q then cross p q/2 else 0) =
        (∑ p,∑ q,if o p<o q then cross p q else 0)/2 := by
      simp_rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      split_ifs <;> simp
    unfold F
    simp only [Finset.sum_add_distrib,d]
    rw [sw,halfE]
    ring
  rw [e] at core
  have hC : (∑ p : Q, ∑ q : Q,C)=((Fintype.card Q:ℝ)^2*C) := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two]
    ring
  rwa [hC] at core

#print axioms quant_source_ordered_loss_bound
end
end LeanSuite.PPTSlot

