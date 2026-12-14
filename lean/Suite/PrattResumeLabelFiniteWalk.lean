import Suite.PrattResumeLabelDownWords

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Reverse orientation: a downward word carries the product of the
    increasing transition probabilities along the reversed edges. -/
def prattReverseTransitionMass (c : ℕ→ℝ) : ℕ→List ℕ→ℝ
  | _,[] => 1
  | q,r::w => (c q/c r)*prattReverseTransitionMass c r w

theorem pratt_reverse_transition_telescopes (c : ℕ→ℝ) (q : ℕ) (w : List ℕ)
    (hq : 0<c q) (hW : ∀ p∈w,0<c p) :
    prattReverseTransitionMass c q w=c q/c (w.getLastD q) := by
  induction w generalizing q with
  | nil => simp [prattReverseTransitionMass,hq.ne']
  | cons r w ih =>
    have hr := hW r (List.mem_cons_self ..)
    rw [prattReverseTransitionMass,ih r hr (fun p hp=>hW p (List.mem_cons_of_mem _ hp))]
    have E : (r::w).getLastD q=w.getLastD r := by cases w <;> rfl
    rw [E]
    by_cases H : c (w.getLastD r)=0
    · rw [H]; simp
    · field_simp [hr.ne',H]

theorem pratt_down_word_card_log_bound (p : ℕ) (hp : p.Prime) :
    ((prattDownWords p).card:ℝ)≤(2/Real.log 2)*Real.log p := by
  have H := pratt_down_word_sum_log_bound (fun _=>1) p hp (by simp)
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.abs_cast] using H

/-- Finite-time mismatch bound used before applying Tonelli/monotone
    convergence in the exponential coupling argument. The state-visit
    distribution associated to any finite selection of actual ancestral
    paths is dominated by the logarithmic path multiplicity bound. -/
theorem pratt_label_finite_mismatch (q₀ : ℕ) (Q : Finset ℕ)
    (W : ℕ→Finset (List ℕ)) (c D : ℕ→ℝ) (hc₀ : 0<c q₀)
    (hQ : ∀ p∈Q,p.Prime ∧ 0<c p ∧ 0≤D p)
    (hSub : ∀ p∈Q,W p⊆prattDownWords p)
    (hTerm : ∀ p∈Q,∀ w∈W p,w.getLastD p=q₀)
    (hPos : ∀ p∈Q,∀ w∈W p,∀ r∈w,0<c r) :
    ∑ p∈Q,∑ w∈W p,prattReverseTransitionMass c p w*D p≤
      (2/(Real.log 2*c q₀))*(∑ p∈Q,Real.log p*c p*D p) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have HH := hQ p hp
  have Hc₀ : ((W p).card:ℝ)≤(prattDownWords p).card := by
    exact_mod_cast Finset.card_le_card (hSub p hp)
  have Hc := Hc₀.trans (pratt_down_word_card_log_bound p HH.1)
  have HE : (∑ w∈W p,prattReverseTransitionMass c p w*D p)=
      ((W p).card:ℝ)*(c p/c q₀*D p) := by
    rw [show (∑ w∈W p,prattReverseTransitionMass c p w*D p)=
        ∑ w∈W p,c p/c q₀*D p by
      apply Finset.sum_congr rfl
      intro w hw
      rw [pratt_reverse_transition_telescopes c p w HH.2.1 (hPos p hp w hw),hTerm p hp w hw]]
    simp only [Finset.sum_const,nsmul_eq_mul]
  rw [HE]
  exact (mul_le_mul_of_nonneg_right Hc (mul_nonneg (div_nonneg HH.2.1.le hc₀.le) HH.2.2)).trans_eq (by ring)

#print axioms pratt_label_finite_mismatch
end
end Pratt
