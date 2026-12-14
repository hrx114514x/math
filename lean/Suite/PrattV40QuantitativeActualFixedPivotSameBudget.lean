import Suite.PrattV40QuantitativeSamePrimeLedger
import Suite.PrattV40QuantitativeMultiSamePrimeAccount
import Suite.PrattV40QuantitativeActualAllClockJointMass
import Suite.PrattV40QuantitativeActualMultiCountableContinuation

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

/-- The old same-prime hypothesis is discharged for the actual selected
prime set directly from the literal pointwise law. -/
theorem actual_fixed_pivot_same_prime_budget (eta : ℝ) (hη : eta < 1/100) :
    ∀ᶠ n : ℝ in atTop, ∀ (P L : Finset ℕ) (hLP : L ⊆ P)
      (hP : ∀ p ∈ P,p.Prime) (hL : ∀ p ∈ L,p.Prime) (h2L : 2 ∈ L)
      (m : ℕ) (b : Pratt.PrattFKLState P) (R : Finset P) (W : Finset ℕ)
      (nk : ℕ) (s : ℕ), 1 ≤ nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ p ∈ R,p.val ∉ L ∧ n ≤ (p.val:ℝ) ∧ p.val ≤ 2*nk) →
      (∀ j ∈ W,s ≤ j ∧ j ≤ m) → (W.card:ℝ) ≤ 2*Real.log n →
      let c := restrictFKLState hLP b
      let G := sourceMultiVirtualFinset hL h2L m c n eta s
      let ρ := fun t => (smoothHistoryWeight hL m c t).toReal
      let C (j : ℕ) := sourceActualSolidOffset hL m c j
      let d (i j : P×ℕ) := sourceFiniteJointMass G ρ (C i.2) (C j.2)
        i.1.val j.1.val (normalizedFKLState b i.1) (normalizedFKLState b j.1)
      let F := R.product W
      (∑ i ∈ F,∑ j ∈ F, if i.1 = j.1 ∧ i.2 ≠ j.2 then d i j else 0) ≤ 1 := by
  filter_upwards [source_actual_same_prime_any_clock_pair eta (1/100) hη,
    source_multi_same_prime_sum_small 4 (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℝ)] with n hLaws hN hLog hn
  intro P L hLP hP hL h2L m b R W nk s hnk hTop hR hW hJ c G ρ C d F
  have hG : ∀ t ∈ G,SourceMultiContinuationBudget hL m c n eta s t :=
    fun t ht => (mem_sourceMultiVirtualFinset hL h2L m c n eta s (by linarith) t).mp ht
  let bnd := 2*Real.exp ((-2+4*(1/100))*Real.log n)
  have hb : 0 ≤ bnd := by positivity
  have hPt (p : P) (hp : p ∈ R) (j : ℕ) (hj : j ∈ W) (l : ℕ) (hl : l ∈ W) (hne : j ≠ l) :
      d (p,j) (p,l) ≤ bnd := hLaws L hL h2L m c G j l p.val (normalizedFKLState b p)
    nk s (by exact_mod_cast hnk) hTop hG (hW j hj).1 (hW l hl).1 (hW j hj).2 (hW l hl).2
    hne (hP p.val p.property) (hR p hp).1 (hR p hp).2.1 (by exact_mod_cast (hR p hp).2.2)
  have hCard : (R.card:ℝ) ≤ 2*(nk:ℝ) := by
    have hs : R.image Subtype.val ⊆ Finset.Icc 1 (2*nk) := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_Icc.mpr ⟨(hP _ p.property).pos,(hR p hp).2.2⟩
    have H := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Nat.card_Icc] at H
    exact_mod_cast (show R.card ≤ 2*nk by omega)
  have H := source_same_prime_ledger R W d bnd hb hPt
  refine le_trans ?_ (H.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCard (sq_nonneg ((W.card:ℕ):ℝ))) hb).trans ?_))
  · apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : i.1 = j.1 ∧ i.2 ≠ j.2
    · simp only [if_pos h,le_refl]
    · simp only [if_neg h,le_refl]
  · have Hn := hN nk 1 W.card (by exact_mod_cast (show 0<nk by omega)) hTop
      (by norm_num) (by linarith) (Nat.cast_nonneg _) hJ
    have he : (4:ℝ)*(1*(((W.card:ℕ):ℝ)^2))*(nk:ℝ)*Real.exp ((-2+4/100)*Real.log n) =
        (2*(nk:ℝ))*(((W.card:ℕ):ℝ)^2)*bnd := by dsimp [bnd]; ring_nf
    rw [← he]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using Hn

#print axioms actual_fixed_pivot_same_prime_budget
end
end QuantitativePratt
