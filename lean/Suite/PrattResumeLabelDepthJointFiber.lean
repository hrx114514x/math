import Suite.PrattResumeLabelDepthFourier
import Suite.PrattResumeLabelActualDeficitLower
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000

def prattLabelDepthRelativeOccurrence (p q j : ℕ) : ℝ :=
  ((prattLabelDepthOccurrences p j q).card:ℝ)/Real.log (p:ℝ)

theorem pratt_label_depth_joint_fiber (p q : ℕ) :
    Summable (prattLabelDepthRelativeOccurrence p q) ∧
    (∑' j,prattLabelDepthRelativeOccurrence p q j)=prattLabelRelativeOccurrence p q := by
  let P := prattOccurrences p q
  let J := P.image List.length
  have hS (j : ℕ) (hj : j∉J) : prattLabelDepthRelativeOccurrence p q j=0 := by
    have hZ : prattLabelDepthOccurrences p j q=∅ := by
      ext w
      simp only [prattLabelDepthOccurrences,Finset.mem_filter,Finset.not_mem_empty,iff_false]
      intro ⟨hw,he⟩
      exact hj (Finset.mem_image.mpr ⟨w,hw,he⟩)
    simp [prattLabelDepthRelativeOccurrence,hZ]
  have hA : (∑ j∈J, (prattLabelDepthOccurrences p j q).card)=P.card := by
    have H (w : List ℕ) (hw : w∈P) : w.length∈J := Finset.mem_image_of_mem _ hw
    simp only [prattLabelDepthOccurrences]
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      (Finset.sum_fiberwise_of_maps_to H (fun _=>1:List ℕ→ℕ))
  refine ⟨summable_of_ne_finset_zero hS,?_⟩
  rw [tsum_eq_sum hS]
  unfold prattLabelDepthRelativeOccurrence prattLabelRelativeOccurrence
  rw [←Finset.sum_div,←Nat.cast_sum,hA]

theorem pratt_label_depth_joint_fiber_indicator (p q j : ℕ) :
    (∑ w∈(prattDownWords p).filter (fun w=>w.length=j),
      (if w.getLastD p=q then (1:ℝ) else 0))/Real.log (p:ℝ)=
    prattLabelDepthRelativeOccurrence p q j := by
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hEq : ((prattDownWords p).filter (fun w=>w.length=j)).filter (fun w=>w.getLastD p=q)=
      prattLabelDepthOccurrences p j q := by
    ext w
    simp only [prattLabelDepthOccurrences,prattOccurrences,Finset.mem_filter]
    tauto
  rw [hEq]
  rfl

#print axioms pratt_label_depth_joint_fiber
#print axioms pratt_label_depth_joint_fiber_indicator
end
end Pratt
