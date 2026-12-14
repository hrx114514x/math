import Suite.FranklV10MaskedOrderInvariance
import Suite.FranklV10MaskedFixedThresholdBound

namespace FranklV10MaskedBernoulliProduct
open Finset Function FranklV10MaskedConcreteChain FranklV10MaskedInfoDigit FranklV10MaskedCurveOptimizer
open FranklV10MaskedOrderInvariance FranklV10MaskedThresholdProcess FranklV10MaskedFixedThresholdLaw
open FranklV10MaskedFixedThresholdBound FranklV10MaskedSubsetDeficit FranklV10MaskedWorld
noncomputable section
variable {V : Type*}

theorem history_card (n : ℕ) : Fintype.card (History n)=2^n := by
  induction n with
  | zero => simp [History]
  | succ n ih =>
    change Fintype.card (History n×Bool)=2^(n+1)
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ]

def binaryHistoryEquiv (n : ℕ) : Binary n≃History n :=
  Equiv.ofBijective (trace binaryBit n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨binaryTrace_injective n,by rw [history_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]⟩)

theorem history_digit_equiv (n : ℕ) (v : Binary n) (i : Fin n) :
    historyDigit n (binaryHistoryEquiv n v) i=v i :=
  (historyDigit_trace binaryBit v i.isLt).trans (binaryBit_fin v i)

theorem bernoulli_product_word (b : ℕ→ℝ) (n : ℕ) (u : History n) :
    sampleRight b n u=∏ i : Fin n,bernoulliMass (b i) (historyDigit n u i) := by
  induction n with
  | zero => simp [sampleRight]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hlast : historyDigit (n+1) u (Fin.last n)=u.2 := by
      change (if n=n then u.2 else historyDigit n u.1 n)=_
      simp
    have hcast (i : Fin n) : historyDigit (n+1) u i.castSucc=historyDigit n u.1 i := by
      change (if (i:ℕ)=n then u.2 else historyDigit n u.1 i)=_
      rw [if_neg (ne_of_lt i.isLt)]
    simp_rw [hlast,hcast]
    change sampleRight b n u.1*bernoulliMass (b n) u.2=_
    rw [ih]
    rfl

/-- Exact independent path expectation, recoded as a sum over all
ordinary Boolean masks with product Bernoulli weights. -/
theorem comparison_deficit_product (Y : Words V) (b : ℕ→ℝ) (n : ℕ) :
    comparisonDeficit Y b n =
      ∑ v : Binary n,(∏ i : Fin n,bernoulliMass (b i) (v i))*
        subsetTotalCorrelation Y.support Y.mass (fun (w : V) (j : Fin n) => Y.bit w j)
          (univ.filter (fun i => v i=true)) := by
  unfold comparisonDeficit
  symm
  apply Fintype.sum_equiv (binaryHistoryEquiv n)
  intro v
  rw [bernoulli_product_word]
  simp_rw [historyMask,history_digit_equiv]

end
end FranklV10MaskedBernoulliProduct
#print axioms FranklV10MaskedBernoulliProduct.comparison_deficit_product
