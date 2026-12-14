import Suite.PrattV40QuantitativeInfiniteActualChoiceNormalized
import Suite.PrattV40QuantitativeStationaryActualRowMean

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

def sourceInfiniteLogD (b : SourceInfiniteState) : ℝ≥0∞ :=
  ∑' p : SourcePrimeIndex,if b p=1 then ENNReal.ofReal (Real.log (p.val:ℝ)) else 0

theorem source_infinite_row_expected_log_bound
    {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (b : SourceInfiniteState) (hb : sourceInfiniteSupportedAt P b) :
    (∑' u : SourceInfiniteChoice b,sourceInfiniteChoiceWeight u*ENNReal.ofReal (Real.log (u.m:ℝ)))≤
      2*sourceInfiniteLogD b := by
  let E := sourceInfiniteChoice_equiv_smooth hP b hb
  let b' := sourceInfiniteAtCutoff hP b
  have he (u : SourceInfiniteChoice b) :
      sourceInfiniteChoiceWeight u*ENNReal.ofReal (Real.log (u.m:ℝ)) =
      smoothChoiceWeight (E u)*ENNReal.ofReal (Real.log (smoothChoiceMultiplier (E u):ℝ)) := by
    unfold E sourceInfiniteChoice_equiv_smooth sourceInfiniteChoiceWeight smoothChoiceWeight
    change _=ENNReal.ofReal (1/(smoothChoiceMultiplier (sourceInfiniteChoice_project hP b
      ⟨u,sourceInfiniteChoice_prime_support b hb u⟩):ℝ))*
      ENNReal.ofReal (Real.log (smoothChoiceMultiplier (sourceInfiniteChoice_project hP b
        ⟨u,sourceInfiniteChoice_prime_support b hb u⟩):ℝ))
    rw [sourceInfiniteChoice_project_word]
  simp_rw [he]
  rw [E.tsum_eq (fun u=>smoothChoiceWeight u*ENNReal.ofReal (Real.log (smoothChoiceMultiplier u:ℝ)))]
  refine (source_smoothChoice_log_mean_bound P hP b').trans ?_
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  apply mul_le_mul_left'
  let D := Pratt.prattFKLRowSupport b'
  let f (p : D) : SourcePrimeIndex := ⟨p.val.val,hP p.val.val p.val.property⟩
  have hI : Function.Injective f := fun a q h=>Subtype.ext (Subtype.ext (congrArg (fun p : SourcePrimeIndex=>p.val) h))
  have H (p : D) : b (f p)=1 := by
    have hp := p.property
    change p.val∈Finset.univ.filter (fun q : P=>b' q=1) at hp
    exact (Finset.mem_filter.mp hp).2
  let g (p : SourcePrimeIndex) :=
    if b p=1 then ENNReal.ofReal (Real.log (p.val:ℝ)) else 0
  unfold sourceSmoothLogD sourceInfiniteLogD
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _=>Real.log_nonneg (by
    exact_mod_cast (hP p.val.val p.val.property).one_lt.le))]
  calc
    _ = ∑ p : D,g (f p) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show g (f p)=ENNReal.ofReal (Real.log (p.val.val:ℝ)) by simp [g,H,f]]
    _ = ∑ p∈Finset.univ.image f,g p :=
      (Finset.sum_image (fun p _ q _ h=>hI h)).symm
    _ ≤ _ := ENNReal.sum_le_tsum _

#print axioms source_infinite_row_expected_log_bound
end
end QuantitativePratt
