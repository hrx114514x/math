import Suite.PrattResumeLabelMixedModelExact
import Suite.PrattResumeLabelDepthFirst
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

def prattLabelComplexDiagonalModel (N : ℕ) (F G : ℕ→ℂ) : ℂ :=
  ∑ q∈(Finset.Icc 1 N).filter Nat.Prime,F q*star (G q)/(((q:ℝ):ℂ)-1)

def prattLabelComplexOffDiagonalModel (N : ℕ) (F G : ℕ→ℂ) : ℂ :=
  ∑ z∈prattLabelPrimePairCut N,F z.1/(((z.1:ℝ):ℂ)-1)*
    star (G z.2/(((z.2:ℝ):ℂ)-1))

theorem pratt_label_complex_mixed_model_exact (X : ℕ) (F G : ℕ→ℂ) :
    prattLabelMixedDyadModel X F G=
      prattLabelComplexDiagonalModel (prattLabelInteriorNatCut X) F G+
      prattLabelComplexOffDiagonalModel (prattLabelInteriorNatCut X) F G := by
  unfold prattLabelMixedDyadModel
  apply Complex.ext
  · change prattLabelBilinearDyadModel X (fun q=>(F q).re) (fun q=>(G q).re)+
      prattLabelBilinearDyadModel X (fun q=>(F q).im) (fun q=>(G q).im)=_
    simp only [pratt_label_bilinear_model_exact,prattLabelPrimeChildModel,
      prattLabelComplexDiagonalModel,prattLabelComplexOffDiagonalModel,Complex.add_re,
      Complex.re_sum,pratt_label_divisor_coordinate_re,pratt_label_divisor_coordinate_im,
      Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
      mul_neg,sub_neg_eq_add,add_div,Finset.sum_add_distrib]
    ring
  · change prattLabelBilinearDyadModel X (fun q=>(F q).im) (fun q=>(G q).re)-
      prattLabelBilinearDyadModel X (fun q=>(F q).re) (fun q=>(G q).im)=_
    simp only [pratt_label_bilinear_model_exact,prattLabelPrimeChildModel,
      prattLabelComplexDiagonalModel,prattLabelComplexOffDiagonalModel,Complex.add_im,
      Complex.im_sum,pratt_label_divisor_coordinate_re,pratt_label_divisor_coordinate_im,
      Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      mul_neg,neg_add_eq_sub,sub_div,Finset.sum_sub_distrib]
    ring

#print axioms pratt_label_complex_mixed_model_exact
end
end Pratt
