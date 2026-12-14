import Suite.PrattV40QuantitativeFixedLongHeightWordTwo
import Suite.PrattV40QuantitativeFixedLongUniformPower
import Suite.PrattV40QuantitativeSourceCarmichaelPowerMass
import Suite.PrattResumeFKLLargeWeighted

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_uniform_prime_recipient_reciprocal (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ X : ℕ,1≤X→∀ q : ℕ,q.Prime→2<q→
    ∀ Z : Finset (List ℕ),
      (∀ w∈Z,(∀ m∈w,0<m) ∧ (∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) ∧
        Pratt.readPrimePath q w≤X) →
      (∑ p∈Z.image (Pratt.readPrimePath q),1/(p:ℝ))≤ C*(X:ℝ)^η/(q:ℝ) := by
  let s := 1+η
  have hs : 1<s := by dsimp [s]; linarith
  obtain ⟨y,hy,A,hA,H⟩ := Pratt.pratt_fkl_large_start_weight s hs
  obtain ⟨C,hC,HC⟩ := Pratt.pratt_fkl_small_start_extension s A hs hA y H
  refine ⟨C,hC,?_⟩
  intro X hX q hq hq2 Z hz
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq.pos
  have hW2 (w : List ℕ) (hw : w∈Z) : ∀ m∈w,2≤m :=
    source_all_positive_prime_word_gt_two q hq2 w (hz w hw).1 (hz w hw).2.1
  have hM := HC q hq Z (fun w hw=>⟨hW2 w hw,(hz w hw).2.1⟩)
  have hSingle (w : List ℕ) (hw : w∈Z) :
      1/(Pratt.readPrimePath q w:ℝ) ≤ ((X:ℝ)^η/(q:ℝ))*Pratt.prattFKLChainWeight s w := by
    have hp0 : (0:ℝ)<w.prod := by exact_mod_cast source_nat_prod_pos w (hz w hw).1
    have hpw : w.prod≤Pratt.readPrimePath q w :=
      (Nat.le_mul_of_pos_left _ hq.pos).trans (source_readPrimePath_mul_prod_le q w)
    have hZ' : (w.prod:ℝ)≤X := by exact_mod_cast hpw.trans (hz w hw).2.2
    have H₀ : (q:ℝ)*(w.prod:ℝ)≤Pratt.readPrimePath q w := by exact_mod_cast source_readPrimePath_mul_prod_le q w
    have hPow := Real.rpow_le_rpow hp0.le hZ' hη.le
    have HW : Pratt.prattFKLChainWeight s w = (w.prod:ℝ)^(-s) := by
      have hh := (source_fixed_weight_eq_real s w).symm.trans (source_shiftWordWeight_eq_prod s w)
      have h' := congrArg ENNReal.toReal hh
      rw [ENNReal.toReal_ofReal (show 0≤Pratt.prattFKLChainWeight s w from
        Pratt.fkl_word_weight_nonneg _ (fun _=>by positivity) w),ENNReal.toReal_ofReal (by positivity)] at h'
      exact h'
    have hFold : (w.prod:ℝ)^η*(w.prod:ℝ)^(-s)=1/(w.prod:ℝ) := by
      rw [←Real.rpow_add hp0,show η+-s=(-1:ℝ) by dsimp [s]; ring,Real.rpow_neg_one,one_div]
    refine (one_div_le_one_div_of_le (by positivity) H₀).trans ?_
    rw [HW,←one_div_mul_one_div,←hFold]
    calc
      _ = (w.prod:ℝ)^η/(q:ℝ)*(w.prod:ℝ)^(-s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPow hq0.le) (by positivity)
  calc
    _ ≤ ∑ w∈Z,1/(Pratt.readPrimePath q w:ℝ) :=
      Finset.sum_image_le_of_nonneg (g:=Pratt.readPrimePath q) (f:=fun p : ℕ=>1/(p:ℝ))
        (fun _ _=>by positivity)
    _ ≤ ∑ w∈Z,((X:ℝ)^η/(q:ℝ))*Pratt.prattFKLChainWeight s w := Finset.sum_le_sum hSingle
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      calc
        _ ≤ ((X:ℝ)^η/(q:ℝ))*C := mul_le_mul_of_nonneg_left hM (by positivity)
        _ = _ := by ring

#print axioms source_uniform_prime_recipient_reciprocal
end
end QuantitativePratt
