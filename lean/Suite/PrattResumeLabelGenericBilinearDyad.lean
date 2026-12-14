import Suite.PrattResumeLabelGenericSquareDyad
import Mathlib.Data.Complex.BigOperators
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelQuadraticDyadModel (X : ℕ) (Y : ℕ→ℝ) : ℝ :=
  prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)+
    prattLabelTriangularOffDiag Y (prattLabelInteriorNatCut X)

def prattLabelBilinearDyadModel (X : ℕ) (Y Z : ℕ→ℝ) : ℝ :=
  (prattLabelQuadraticDyadModel X (fun q=>Y q+Z q)-
    prattLabelQuadraticDyadModel X (fun q=>Y q-Z q))/4

def prattLabelMixedDyadModel (X : ℕ) (Y Z : ℕ→ℂ) : ℂ :=
  ⟨prattLabelBilinearDyadModel X (fun q=>(Y q).re) (fun q=>(Z q).re)+
    prattLabelBilinearDyadModel X (fun q=>(Y q).im) (fun q=>(Z q).im),
    prattLabelBilinearDyadModel X (fun q=>(Y q).im) (fun q=>(Z q).re)-
    prattLabelBilinearDyadModel X (fun q=>(Y q).re) (fun q=>(Z q).im)⟩

theorem pratt_labels_generic_bilinear_child_dyad (H : PrattLabelsExternalH)
    (a B d : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 0<B) (hd : 1-a<d) :
    ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ Y Z : ℕ→ℝ,(∀ q,q.Prime→|Y q|≤B*Real.log (q:ℝ)) →
      (∀ q,q.Prime→|Z q|≤B*Real.log (q:ℝ)) →
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        (∑ q∈children p,Y q)*(∑ q∈children p,Z q))-
        (X:ℝ)/U*prattLabelBilinearDyadModel X Y Z|≤(X:ℝ)*U^d/2 := by
  filter_upwards [pratt_labels_generic_quadratic_child_dyad H a (2*B) d ha ha' (by positivity) hd]
    with X HX
  dsimp only
  intro Y Z hY hZ
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let U := Real.log (X:ℝ)
  let Yp (q : ℕ) := Y q+Z q
  let Ym (q : ℕ) := Y q-Z q
  have hp (q : ℕ) (hq : q.Prime) : |Yp q|≤(2*B)*Real.log (q:ℝ) :=
    (abs_add_le _ _).trans ((add_le_add (hY q hq) (hZ q hq)).trans_eq (by ring))
  have hm (q : ℕ) (hq : q.Prime) : |Ym q|≤(2*B)*Real.log (q:ℝ) :=
    (abs_sub _ _).trans ((add_le_add (hY q hq) (hZ q hq)).trans_eq (by ring))
  have HY := HX Yp hp
  have HZ := HX Ym hm
  change |(∑ p∈P,(∑ q∈children p,Yp q)^2)-(X:ℝ)/U*prattLabelQuadraticDyadModel X Yp|≤_ at HY
  change |(∑ p∈P,(∑ q∈children p,Ym q)^2)-(X:ℝ)/U*prattLabelQuadraticDyadModel X Ym|≤_ at HZ
  have hPol : (∑ p∈P,(∑ q∈children p,Y q)*(∑ q∈children p,Z q))=
      ((∑ p∈P,(∑ q∈children p,Yp q)^2)-(∑ p∈P,(∑ q∈children p,Ym q)^2))/4 := by
    rw [←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    unfold Yp Ym
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  let L₁ := (∑ p∈P,(∑ q∈children p,Yp q)^2)-(X:ℝ)/U*prattLabelQuadraticDyadModel X Yp
  let L₂ := (∑ p∈P,(∑ q∈children p,Ym q)^2)-(X:ℝ)/U*prattLabelQuadraticDyadModel X Ym
  change |(∑ p∈P,(∑ q∈children p,Y q)*(∑ q∈children p,Z q))-
    (X:ℝ)/U*prattLabelBilinearDyadModel X Y Z|≤_
  rw [hPol,show _/4-(X:ℝ)/U*prattLabelBilinearDyadModel X Y Z=(L₁-L₂)/4 by
    unfold prattLabelBilinearDyadModel L₁ L₂ Yp Ym; ring]
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  have hT : |L₁-L₂|≤(X:ℝ)*U^d+(X:ℝ)*U^d :=
    (abs_sub _ _).trans (add_le_add HY HZ)
  exact (div_le_div_of_nonneg_right hT (by norm_num)).trans_eq (by ring)

theorem pratt_labels_generic_mixed_child_dyad (H : PrattLabelsExternalH)
    (a B d : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 0<B) (hd : 1-a<d) :
    ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ Y Z : ℕ→ℂ,(∀ q,q.Prime→‖Y q‖≤B*Real.log (q:ℝ)) →
      (∀ q,q.Prime→‖Z q‖≤B*Real.log (q:ℝ)) →
      ‖(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
        (∑ q∈children p,Y q)*(star (∑ q∈children p,Z q)))-
        Complex.ofReal ((X:ℝ)/U)*prattLabelMixedDyadModel X Y Z‖≤2*(X:ℝ)*U^d := by
  filter_upwards [pratt_labels_generic_bilinear_child_dyad H a B d ha ha' hB hd] with X HX
  dsimp only
  intro Y Z hY hZ
  have YR (q : ℕ) (hq : q.Prime) := (Complex.abs_re_le_norm (Y q)).trans (hY q hq)
  have YI (q : ℕ) (hq : q.Prime) := (Complex.abs_im_le_norm (Y q)).trans (hY q hq)
  have ZR (q : ℕ) (hq : q.Prime) := (Complex.abs_re_le_norm (Z q)).trans (hZ q hq)
  have ZI (q : ℕ) (hq : q.Prime) := (Complex.abs_im_le_norm (Z q)).trans (hZ q hq)
  have H₁ := HX _ _ YR ZR
  have H₂ := HX _ _ YI ZI
  have H₃ := HX _ _ YI ZR
  have H₄ := HX _ _ YR ZI
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,Complex.mul_re,
    Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    prattLabelMixedDyadModel,zero_mul,sub_zero,add_zero]
  simp only [mul_neg,sub_neg_eq_add,neg_add_eq_sub]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hr := (abs_add_le _ _).trans (add_le_add H₁ H₂)
  have hi := (abs_sub _ _).trans (add_le_add H₃ H₄)
  convert add_le_add hr hi using 1 <;> ring

#print axioms pratt_labels_generic_bilinear_child_dyad
#print axioms pratt_labels_generic_mixed_child_dyad
end
end Pratt
