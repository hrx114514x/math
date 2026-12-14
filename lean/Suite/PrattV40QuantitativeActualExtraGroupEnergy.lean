import Suite.PrattV40QuantitativeExtraMarkEarlierGroups

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

/-- The bound applies to any fixed prior residue assignment; the only
input is the energy over the literal pairs between earlier and later groups. -/
theorem source_actual_extra_group_energy {I Q : Type*}
    (A : Finset I) (V : Finset Q) (P : I → Type*) [∀ a,Fintype (P a)]
    (X : ∀ a,P a → Type*) (Y : Q → Type*) [∀ q,Fintype (Y q)]
    (S : ∀ a p q, Finset (X a p × Y q)) (x : ∀ a p,X a p)
    (scale : I → ℝ) (pval : ∀ a,P a → ℝ) (nmax E : ℝ)
    (hY : ∀ q ∈ V,0 < Fintype.card (Y q))
    (hscale : ∀ a ∈ A,0 < scale a ∧ scale a ≤ nmax)
    (hP : ∀ a ∈ A,∀ p,0 < pval a p ∧ pval a p ≤ 2*scale a)
    (hE : (∑ q ∈ V,∑ a ∈ A,∑ p : P a,
      ((S a p q).card:ℝ)/(pval a p*Fintype.card (Y q))) ≤ E) :
    let u := fun a => Real.exp ((93/100)*Real.log (scale a))
    (∑ q ∈ V, ((A.biUnion (fun a => sourceExtraMarkAt P X Y S x u a q)).card:ℝ) /
      Fintype.card (Y q)) ≤ 2*Real.exp ((7/100)*Real.log nmax)*E := by
  intro u
  have hC := source_literal_extra_mark_group_charge A V P X Y S x u
    (fun a _ => Real.exp_pos _) hY
  refine hC.trans ?_
  have hpt (q : Q) (hq : q ∈ V) (a : I) (ha : a ∈ A) (p : P a) :
      (((S a p q).card:ℝ)/Fintype.card (Y q))/u a ≤
        (2*Real.exp ((7/100)*Real.log nmax))*
          (((S a p q).card:ℝ)/(pval a p*Fintype.card (Y q))) := by
    let w := ((S a p q).card:ℝ)/(pval a p*Fintype.card (Y q))
    have hw : 0 ≤ w := by
      dsimp [w]
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hP a ha p).1.le (Nat.cast_nonneg _))
    have hwd : (pval a p)*w = ((S a p q).card:ℝ)/Fintype.card (Y q) := by
      dsimp only [w]
      have hp := (hP a ha p).1.ne'
      have hq' : (Fintype.card (Y q):ℝ) ≠ 0 := by exact_mod_cast (hY q hq).ne'
      field_simp
      ring
    have he : (scale a)/u a = Real.exp ((7/100)*Real.log (scale a)) := by
      change (scale a)/Real.exp ((93/100)*Real.log (scale a)) = _
      rw [show scale a / Real.exp ((93/100)*Real.log (scale a)) =
        Real.exp (Real.log (scale a))/Real.exp ((93/100)*Real.log (scale a)) by rw [Real.exp_log (hscale a ha).1],
        ← Real.exp_sub]
      congr 1
      ring
    have hm : Real.exp ((7/100)*Real.log (scale a)) ≤ Real.exp ((7/100)*Real.log nmax) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.log_le_log (hscale a ha).1 (hscale a ha).2) (by norm_num))
    change _ ≤ (2*Real.exp ((7/100)*Real.log nmax))*w
    rw [← hwd]
    calc
      _ ≤ (2*scale a*w)/u a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hP a ha p).2 hw)
          (Real.exp_nonneg _)
      _ = (2*((scale a)/u a))*w := by ring
      _ ≤ _ := by
        rw [he]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hw
  suffices H : (∑ q ∈ V,∑ a ∈ A,(∑ p : P a,((S a p q).card:ℝ)/Fintype.card (Y q))/u a) ≤
      (2*Real.exp ((7/100)*Real.log nmax)) *
        (∑ q ∈ V,∑ a ∈ A,∑ p : P a,((S a p q).card:ℝ)/(pval a p*Fintype.card (Y q))) from
    H.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  simp_rw [Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun a ha => Finset.sum_le_sum
    (fun p _ => hpt q hq a ha p)))

#print axioms source_actual_extra_group_energy
end
end QuantitativePratt
