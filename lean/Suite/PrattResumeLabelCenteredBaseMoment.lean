import Suite.PrattResumeLabelRenewalBounds
import Suite.PrattResumeLabelCentered
import Suite.PrattResumeLabelBootstrapIterate

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattLabelCenteredActualMoment (g : ℕ→ℝ) (c : ℝ) (u : ℝ) : ℝ :=
  prattLabelRenewalProfile (fun p=>prattLabelCentered g c p^2) u

theorem pratt_label_centered_actual_pointwise (g : ℕ→ℝ) (c : ℝ)
    (hg : ∀ q,q.Prime→|g q|≤1) (hc : |c|≤8) (p : ℕ) (hp : p.Prime) :
    |prattLabelCentered g c p|≤(2/Real.log 2+8)*Real.log (p:ℝ) := by
  unfold prattLabelCentered
  refine (abs_sub _ _).trans ?_
  have hl : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  rw [abs_mul,abs_of_nonneg hl]
  exact (add_le_add (labelCost_abs_log_bound g p hp hg)
    (mul_le_mul_of_nonneg_right hc hl)).trans_eq (by ring)

/-- The actual β=0 entry point of the centered second-moment bootstrap,
using only the elementary upper prime count implicit in the renewal bounds. -/
theorem pratt_label_centered_base_moment :
    ∃ K : ℝ,0<K ∧ ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      ∀ c : ℝ,|c|≤8 → ∀ u : ℝ,0≤u→prattLabelCenteredActualMoment g c u≤K*(1+u) := by
  let B := 2/Real.log 2+8
  have hB : 0<B := by unfold B; positivity
  refine ⟨10*B^2,by positivity,?_⟩
  intro g hg c hc u hu
  let P := (Finset.Icc 1 ⌊Real.exp u⌋₊).filter Nat.Prime
  by_cases hU : u=0
  · subst u
    have HP : ((Finset.Icc 1 ⌊Real.exp 0⌋₊).filter Nat.Prime)=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨hI,hpP⟩:=Finset.mem_filter.mp hp
      have H := (Finset.mem_Icc.mp hI).2
      rw [Real.exp_zero,Nat.floor_one] at H
      exact not_le_of_gt hpP.one_lt H
    unfold prattLabelCenteredActualMoment prattLabelRenewalProfile prattLabelExpPrimeSum
    rw [HP]
    simp
    positivity
  · have hup : 0<u := lt_of_le_of_ne hu (Ne.symm hU)
    have hLocal (p : ℕ) (hp : p∈P) : prattLabelCentered g c p^2≤B^2*u^2 := by
      obtain ⟨hI,hpP⟩:=Finset.mem_filter.mp hp
      have HP := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hI).2
      have HL := Real.log_le_log (by exact_mod_cast hpP.pos) HP
      rw [Real.log_exp] at HL
      have H := (pratt_label_centered_actual_pointwise g c hg hc p hpP).trans
        (mul_le_mul_of_nonneg_left HL hB.le)
      have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
      simpa only [sq_abs,mul_pow] using H'
    have H := pratt_label_renewal_root_bound (fun _=>1) (by intros; norm_num) u hup
    change |Real.exp (-u)*(∑ _p∈P,(1:ℝ))|≤10/u at H
    rw [abs_of_nonneg (by positivity)] at H
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at H
    change Real.exp (-u)*(∑ p∈P,prattLabelCentered g c p^2)≤_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hLocal) (Real.exp_pos _).le).trans ?_
    simp only [Finset.sum_const,nsmul_eq_mul]
    calc
      _ = (B^2*u^2)*(Real.exp (-u)*(P.card:ℝ)) := by ring
      _ ≤ (B^2*u^2)*(10/u) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = (10*B^2)*u := by field_simp [hup.ne'] <;> ring_nf <;> simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (by positivity)

#print axioms pratt_label_centered_base_moment
end
end Pratt
