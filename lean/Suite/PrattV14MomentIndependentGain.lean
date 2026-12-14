import Suite.PrattV14MomentCosetSaving

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem unweighted_fourier_trivial (D : ℕ) [NeZero D] (S : Finset ℕ) (a : ZMod D) :
    ‖∑ m∈S,ZMod.stdAddChar (a*(m:ZMod D))‖ ≤ (S.card:ℝ) := by
  calc
    _ ≤ ∑ m∈S,‖ZMod.stdAddChar (a*(m:ZMod D))‖ := norm_sum_le _ _
    _ = _ := by simp [ZMod.stdAddChar_apply,Circle.norm_coe,nsmul_eq_mul]

/-- Joint absolute moment after fixing all nonselected coordinates.
    The domain is the literal product of selected frequency cosets;
    no independence between the original primitive frequencies is assumed.
    Uniformity on this specific product is the needed hypothesis and is
    represented by the finite average over its full point set. -/
theorem true_frequency_coset_product_saving {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d c k : ι→ℕ) [∀ i, NeZero (d i)] [∀ i, NeZero (c i)]
    (hk : ∀ i,k i<c i) (S : Finset ℕ) (M : ℕ)
    (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B : ι→ℝ) (selected : ι→Prop) [DecidablePred selected]
    (hB : ∀ i,selected i → 1≤B i ∧ B i≤M ∧ B i≤d i) :
    let A (i : ι) := {a : ZMod (d i*c i) // a.val%(c i)=k i}
    (∑ f : (i : ι) → A i, ∏ i, ‖∑ m∈S,ZMod.stdAddChar ((f i).val*(m:ZMod (d i*c i)))‖)/
      (Fintype.card ((i : ι) → A i):ℝ) ≤
      ∏ i, if selected i then Real.sqrt 6*(M:ℝ)/Real.sqrt (B i) else 2*(M:ℝ) := by
  classical
  dsimp only
  let A (i : ι) := {a : ZMod (d i*c i) // a.val%(c i)=k i}
  let f (i : ι) (a : A i) := ‖∑ m∈S,ZMod.stdAddChar (a.val*(m:ZMod (d i*c i)))‖
  rw [show (∑ g : (i : ι) → A i, ∏ i,f i (g i))/(Fintype.card ((i : ι) → A i):ℝ) =
      ∏ i,(∑ a,f i a)/(Fintype.card (A i):ℝ) from uniform_block_product_average f]
  apply Finset.prod_le_prod
  · intro i _
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  · intro i _
    by_cases H : selected i
    · rw [if_pos H]
      exact true_frequency_coset_saving (d i) (c i) (k i) M (hk i) S hS hcard
        (B i) (hB i H).1 (hB i H).2.1 (hB i H).2.2
    · rw [if_neg H,show Fintype.card (A i)=d i from modularCoset_card (d i) (c i) (k i) (hk i)]
      apply (div_le_iff₀ (show 0<(d i:ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (d i)))).mpr
      calc
        _ ≤ ∑ _a : A i,2*(M:ℝ) := by
          apply Finset.sum_le_sum
          intro a _
          exact (unweighted_fourier_trivial _ S a.val).trans (by exact_mod_cast hcard)
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
          show Fintype.card (A i)=d i from modularCoset_card (d i) (c i) (k i) (hk i),mul_comm]

#print axioms true_frequency_coset_product_saving
end
end Pratt
