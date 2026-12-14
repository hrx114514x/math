import Suite.PrattV14ActualSignedFrequencyEndpoint
import Suite.PrattV14ActualPrimitiveMomentBound

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev RawPrimitiveFrequency (r : ι→ℕ) :=
  {a : (i : ι)→ZMod (r i) // ∀ i,(a i).val.Coprime (r i)}

def ActualSignedPrimitiveFrequency (D : ℕ) (r : ι→ℕ) (sign : ι→Bool) :=
  {a : RawPrimitiveFrequency r //
    D∣∑ i,(actualFrequencySignFlip r sign a.val i).val*(D/r i)}

def actualSignedPrimitiveFrequencyEquiv (D : ℕ) (r : ι→ℕ) [∀ i,NeZero (r i)]
    (sign : ι→Bool) :
    ActualSignedPrimitiveFrequency D r sign ≃ ActualPrimitiveFrequencySolution D r := by
  let E := actualFrequencySignFlip r sign
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    exact ⟨⟨E a.val.val,a.prop⟩,(actualFrequencySignFlip_primitive r sign a.val.val).mpr a.val.prop⟩
  · intro a
    let b := E.symm a.val.val
    have hB : E b=a.val.val := E.apply_symm_apply _
    have hp : ∀ i,(b i).val.Coprime (r i) := by
      apply (actualFrequencySignFlip_primitive r sign b).mp
      change ∀ i,(E b i).val.Coprime (r i)
      rw [hB]
      exact a.prop
    exact ⟨⟨b,hp⟩,by change D∣∑ i,(E b i).val*(D/r i); rw [hB]; exact a.val.prop⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    exact E.symm_apply_apply _
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    exact E.apply_symm_apply _

theorem actualSignedPrimitiveFrequencyEquiv_value (D : ℕ) (r : ι→ℕ) [∀ i,NeZero (r i)]
    (sign : ι→Bool) (a : ActualSignedPrimitiveFrequency D r sign) :
    (actualSignedPrimitiveFrequencyEquiv D r sign a).val.val =
      actualFrequencySignFlip r sign a.val.val := rfl

/-- Signed frequency tuple main term reindexes by exact negation of
    the conjugate frequencies, preserving both primitivity and norm. -/
theorem actualSignedPrimitive_abs_reindex (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) [∀ i,NeZero (r i)] (sign : ι→Bool)
    [Fintype (ActualSignedPrimitiveFrequency D r sign)] [Fintype (ActualPrimitiveFrequencySolution D r)]
    (S : Finset ℕ) (c : ι→ℂ) :
    (∑ a : ActualSignedPrimitiveFrequency D r sign,
      ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (a.val.val i)) =
    ∑ a : ActualPrimitiveFrequencySolution D r,
      ∏ i,‖c i‖*actualMomentFourier D hD r hr S i (a.val.val i) := by
  apply Fintype.sum_equiv (actualSignedPrimitiveFrequencyEquiv D r sign)
  intro a
  simp_rw [actualSignedPrimitiveFrequencyEquiv_value,actualMomentFourier_flip]

#print axioms actualSignedPrimitiveFrequencyEquiv
#print axioms actualSignedPrimitive_abs_reindex
end
end Pratt
