import Suite.PrattV14SieveMajorant

namespace Pratt
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- With distinct denominator encodings and a cutoff Z, there really are
    at most Z admissible upper-weight terms. -/
theorem upperSieve_choice_card_le (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ)
    (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z) :
    Fintype.card (UpperSieveChoices B K)≤Z := by
  let f (u : UpperSieveChoices B K) : Fin Z := ⟨upperSieveDenominator u-1,by
    have h0 := (upperSieveDenominator_squarefree hP u).ne_zero
    have h := hZ u
    omega⟩
  have hInj : Function.Injective f := by
    intro a b h
    have H := congrArg Fin.val h
    change upperSieveDenominator a-1=upperSieveDenominator b-1 at H
    have ha := (upperSieveDenominator_squarefree hP a).ne_zero
    have hb := (upperSieveDenominator_squarefree hP b).ne_zero
    exact upperSieveDenominator_inj hP hB (by omega)
  simpa using Fintype.card_le_of_injective f hInj

/-- The finite endpoint-error bookkeeping of the multilinear sieve.
    Residue-class errors may have either sign, but upper-weight signs have
    absolute value one and only Z distinct denominator terms occur. -/
theorem upperSieve_endpoint_bound (B : I→Finset ℕ) (K : I→ℕ) (Z : ℕ) (N : ℝ)
    (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (hZ : ∀ u : UpperSieveChoices B K,upperSieveDenominator u≤Z)
    (C A : UpperSieveChoices B K→ℝ)
    (hE : ∀ u, |C u-A u|≤(upperSieveDenominator u:ℝ))
    (hN : N≤∑ u,(upperSieveSign u:ℝ)*C u) :
    N ≤ (∑ u,(upperSieveSign u:ℝ)*A u)+(Z:ℝ)^2 := by
  have hChoice : (Fintype.card (UpperSieveChoices B K):ℝ)≤Z := by
    exact_mod_cast upperSieve_choice_card_le B K Z hP hB hZ
  have hTerm (u : UpperSieveChoices B K) :
      (upperSieveSign u:ℝ)*C u ≤ (upperSieveSign u:ℝ)*A u+(Z:ℝ) := by
    have H : (upperSieveSign u:ℝ)*(C u-A u) ≤ Z := by
      have Hsign : |(upperSieveSign u:ℝ)|=1 := by exact_mod_cast upperSieveSign_abs u
      calc
        _ ≤ |(upperSieveSign u:ℝ)*(C u-A u)| := le_abs_self _
        _ = |C u-A u| := by rw [abs_mul,Hsign,one_mul]
        _ ≤ (upperSieveDenominator u:ℝ) := hE u
        _ ≤ _ := by exact_mod_cast hZ u
    linarith
  refine hN.trans ((Finset.sum_le_sum (fun u _ => hTerm u)).trans ?_)
  rw [Finset.sum_add_distrib]
  apply add_le_add_left
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two]
  exact mul_le_mul_of_nonneg_right hChoice (by positivity)

#print axioms upperSieve_choice_card_le
#print axioms upperSieve_endpoint_bound
end
end Pratt
