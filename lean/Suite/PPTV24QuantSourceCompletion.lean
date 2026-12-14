import Suite.PPTV24QuantSourceGlobalSOS
import Suite.PPTV24QuantSourceLHermitian
import Suite.PPTV24QuantSourcePT
import Suite.PPTV24QuantSourceExactKernel
import Suite.PPTV24QuantCompletionAMGM
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]

def quantSourceCompletion (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (ord : QuantTestAssignment P k→ℕ) (a : ℕ) (t c : ℝ) :
    Matrix (QuantNewLabel P k s×(QuantSlot k→A)) (QuantNewLabel P k s×(QuantSlot k→A)) ℂ :=
  quantSourceCompleted x u ord ((t^(18*a):ℝ):ℂ) ((c/t^(18*a):ℝ):ℂ)

theorem quant_source_completion_pos_and_bothPT (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (ord : QuantTestAssignment P k→ℕ) (oi : Function.Injective ord)
    (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i)
    (a : ℕ) (t c : ℝ) (ht : 0<t) (hc : 0≤c)
    (large : quantSourceSOSConstant P k s^2≤4*c) :
    (quantSourceCompletion x u ord a t c).PosSemidef ∧
      quantBothPT (quantSourceCompletion x u ord a t c) := by
  have ⟨uPSD,dPSD,ePSD⟩ := quant_source_gram_arrays_pos (k:=k) x u
  have ⟨lPT,uPT,dPT,ePT⟩ := quant_source_literal_arrays_both_PT x u ord xr ur
  constructor
  · exact quantCompletion_from_AB _ _ _ (quant_source_L_isHermitian x u ord)
      uPSD (dPSD.add ePSD) _ _ _ hc (pow_pos ht _) large
      (fun z=>by simpa only [neg_mul] using quant_source_actual_global_sos x u ord oi z)
  · exact quantBothPT_add (quantBothPT_add lPT (quantBothPT_smul _ uPT))
      (quantBothPT_smul _ (quantBothPT_add dPT ePT))

theorem quant_source_completion_exists_fixed_integer (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (ord : QuantTestAssignment P k→ℕ) (oi : Function.Injective ord)
    (xr : ∀ i,star (x i)=x i) (ur : ∀ p j i,star (u p j i)=u p j i) :
    ∃ c : ℕ, ∀ (a : ℕ) (t : ℝ), 0<t →
      (quantSourceCompletion x u ord a t c).PosSemidef ∧
        quantBothPT (quantSourceCompletion x u ord a t c) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (quantSourceSOSConstant P k s^2)
  refine ⟨c,fun a t ht=>quant_source_completion_pos_and_bothPT x u ord oi xr ur a t c ht (Nat.cast_nonneg _) ?_⟩
  linarith only [hc,Nat.cast_nonneg (α:=ℝ) c]

#print axioms quant_source_completion_exists_fixed_integer
end
end LeanSuite.PPTSlot

