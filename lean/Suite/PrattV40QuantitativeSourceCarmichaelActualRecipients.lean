import Suite.PrattV40QuantitativeSourceCarmichaelRecipientMass
import Suite.PrattResumeCarmichaelReachWords
import Suite.PrattResumeFinitePrimeWords

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceActualRecipientWords (X q : ℕ) : Finset (List ℕ) :=
  (Pratt.prattFinitePrimeWords X q).filter (fun w => (∀ m∈w,0<m) ∧
    (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧ Pratt.readPrimePath q w≤X)

def sourceActualRecipients (X q : ℕ) : Finset ℕ :=
  (sourceActualRecipientWords X q).image (Pratt.readPrimePath q)

def sourceExcessivePowerTop (W X : ℕ) : Finset ℕ :=
  (sourcePowerBadParent W X).biUnion (sourceActualRecipients X)

theorem source_actual_pratt_descendant_recipient
    (X p q : ℕ) (hp : p.Prime) (hpX : p≤X) (hq : 2<q)
    (hR : Relation.ReflTransGen sourcePrimeChild p q) :
    p∈sourceActualRecipients X q := by
  have H : Relation.ReflTransGen (Pratt.cutoffHighChild 2) p q := by
    clear hq
    induction hR with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ edge ih =>
      have h : _ ∈ Pratt.children _ := edge
      exact ih.tail ⟨(Pratt.child_prime h).two_le,h⟩
  obtain ⟨w,hW,he⟩:=Pratt.cutoff_descendant_has_actual_word hp hp.two_le H
  have hPrefix (i : ℕ) (hi : i≤w.length) := (hW.2 i hi).2
  have hM := source_all_positive_prime_word_gt_two q hq w hW.1 hPrefix
  have hq0 : 0<q := by omega
  have hEnd : Pratt.readPrimePath q w≤X := he.symm ▸ hpX
  have hw := Pratt.pratt_finite_prime_words_mem X q w hq0 hM hPrefix hEnd
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hW.1,hPrefix,hEnd⟩,he⟩

theorem source_excessive_power_recipients_bound (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ Y X : ℕ,2≤Y→1≤X→
      (∑ p∈sourceExcessivePowerTop (Y^2) X,1/(p:ℝ)) ≤
        C*(X:ℝ)^η*(1+Real.log X)*(1/((Y:ℝ)-1)+1/(Y:ℝ)) := by
  obtain ⟨C,hC,H⟩:=source_uniform_prime_recipient_reciprocal η hη
  refine ⟨C,hC,?_⟩
  intro Y X hY hX
  let R := sourcePowerBadParent (Y^2) X
  have hQ (q : ℕ) (hq : q∈R) : q.Prime ∧ 2<q := by
    obtain ⟨hqI,hP,hB⟩:=Finset.mem_filter.mp hq
    refine ⟨hP,?_⟩
    by_contra! H
    have hQ2 := hP.two_le
    have H' : q=2 := by omega
    subst q
    apply hB
    simp [sourceNoLargeProperPower]
  have hRow (q : ℕ) (hq : q∈R) :
      (∑ p∈sourceActualRecipients X q,1/(p:ℝ))≤ (C*(X:ℝ)^η)*(1/(q:ℝ)) := by
    have H' := H X hX q (hQ q hq).1 (hQ q hq).2 (sourceActualRecipientWords X q)
      (fun w hw=>(Finset.mem_filter.mp hw).2)
    exact H'.trans_eq (div_eq_mul_one_div _ _)
  calc
    _ ≤ ∑ q∈R,∑ p∈sourceActualRecipients X q,1/(p:ℝ) :=
      Pratt.pratt_biUnion_nonneg_sum _ _ _ (fun _=>by positivity)
    _ ≤ ∑ q∈R,(C*(X:ℝ)^η)*(1/(q:ℝ)) := Finset.sum_le_sum hRow
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (source_excessive_power_parent_mass Y X hY hX) (by positivity)).trans_eq (by ring)

#print axioms source_excessive_power_recipients_bound
end
end QuantitativePratt
