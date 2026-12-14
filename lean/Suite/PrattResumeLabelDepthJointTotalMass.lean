import Suite.PrattResumeLabelDepthJointFiber
import Suite.PrattResumeLabelDepthPoissonMoments
import Suite.PrattResumeLabelDepthJointFixedSource
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_depth_relative_total_mass (p : ℕ) :
    Summable (prattLabelRelativeOccurrence p) ∧
    (∑' q,prattLabelRelativeOccurrence p q)=labelCost (fun _=>1) p/Real.log (p:ℝ) := by
  let P := prattDownWords p
  let Q := P.image (fun w=>w.getLastD p)
  have hS (q : ℕ) (hq : q∉Q) : prattLabelRelativeOccurrence p q=0 := by
    have hZ : prattOccurrences p q=∅ := by
      ext w
      simp only [prattOccurrences,Finset.mem_filter,Finset.not_mem_empty,iff_false]
      intro ⟨hw,he⟩
      exact hq (Finset.mem_image.mpr ⟨w,hw,he⟩)
    simp [prattLabelRelativeOccurrence,hZ]
  have hA : (∑ q∈Q,(prattOccurrences p q).card)=P.card := by
    have H (w : List ℕ) (hw : w∈P) : w.getLastD p∈Q := Finset.mem_image_of_mem _ hw
    simp only [prattOccurrences]
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      (Finset.sum_fiberwise_of_maps_to H (fun _=>1:List ℕ→ℕ))
  refine ⟨summable_of_ne_finset_zero hS,?_⟩
  rw [tsum_eq_sum hS,←pratt_down_words_label_sum]
  unfold prattLabelRelativeOccurrence
  rw [←Finset.sum_div,←Nat.cast_sum,hA,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem pratt_label_depth_joint_fiber_dom (c : ℕ→ℝ) (hc : ∀ q,0≤c q)
    (T : ℝ) (hT : 0≤T) (p q : ℕ) :
    0≤prattLabelDepthJointFiberError c T p q ∧
    prattLabelDepthJointFiberError c T p q≤prattLabelRelativeOccurrence p q+c q := by
  let a := prattLabelDepthRelativeOccurrence p q
  let b (j : ℕ) := c q*prattLabelPoisson T j
  have ha (j : ℕ) : 0≤a j := by
    unfold a prattLabelDepthRelativeOccurrence
    exact div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hb (j : ℕ) : 0≤b j := mul_nonneg (hc q) ((pratt_label_depth_poisson_mass T hT).1 j)
  obtain ⟨hA,hA'⟩:=pratt_label_depth_joint_fiber p q
  have hB : Summable b := (pratt_label_depth_poisson_hasSum T).summable.mul_left _
  have hB' : (∑' j,b j)=c q := by
    unfold b
    rw [tsum_mul_left,(pratt_label_depth_poisson_hasSum T).tsum_eq,mul_one]
  let C (j : ℕ) := |a j-b j|
  have hJ (j : ℕ) : C j≤a j+b j := by
    simpa only [C,abs_of_nonneg (ha j),abs_of_nonneg (hb j)] using abs_sub (a j) (b j)
  have hs : Summable C := Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hJ (hA.add hB)
  refine ⟨tsum_nonneg (fun j=>abs_nonneg _),?_⟩
  exact (hs.tsum_le_tsum hJ (hA.add hB)).trans_eq (by rw [hA.tsum_add hB,hA',hB'])

theorem pratt_label_depth_joint_all_tail_bound
    (c : ℕ→ℝ) (hc : ∀ q,0≤c q) (hC : Summable c)
    (T : ℝ) (hT : 0≤T) (p : ℕ) (Q : Finset ℕ) :
    (∑' q,prattLabelDepthJointFiberError c T p q)≤
      (∑ q∈Q,prattLabelDepthJointFiberError c T p q)+
      (labelCost (fun _=>1) p/Real.log (p:ℝ)-∑ q∈Q,prattLabelRelativeOccurrence p q)+
      ((∑' q,c q)-∑ q∈Q,c q) := by
  let a := prattLabelRelativeOccurrence p
  let E := prattLabelDepthJointFiberError c T p
  let m (q : ℕ) := if q∈Q then E q else a q+c q
  have h₀ (q : ℕ) : 0≤a q :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hPt (q : ℕ) : E q≤a q+c q := (pratt_label_depth_joint_fiber_dom c hc T hT p q).2
  have hn (q : ℕ) : 0≤E q := (pratt_label_depth_joint_fiber_dom c hc T hT p q).1
  obtain ⟨hA,hA'⟩:=pratt_label_depth_relative_total_mass p
  have hm : Summable m := by
    refine Summable.of_nonneg_of_le (fun q=>?_ ) (fun q=>?_ ) (hA.add hC)
    · by_cases hq : q∈Q <;> simp [m,hq,hn q,add_nonneg (h₀ q) (hc q)]
    · change m q≤a q+c q
      by_cases hq : q∈Q <;> simp [m,hq,hPt q]
  have hE : Summable E := Summable.of_nonneg_of_le hn hPt (hA.add hC)
  refine (hE.tsum_le_tsum (fun q=>?_ ) hm).trans ?_
  · by_cases hq : q∈Q <;> simp [m,hq,hPt q]
  let R (q : ℕ) := if q∈Q then E q-(a q+c q) else 0
  have hR : Summable R := summable_of_ne_finset_zero (s:=Q) (fun q hq=>by simp [R,hq])
  have hmEq : m=fun q=>a q+c q+R q := by
    funext q
    by_cases hq : q∈Q <;> simp [m,R,hq]
    <;> ring
  have hRT : (∑' q,R q)=∑ q∈Q,R q := tsum_eq_sum (fun q hq=>by simp [R,hq])
  have hRE : (∑ q∈Q,R q)=(∑ q∈Q,E q)-(∑ q∈Q,a q)-(∑ q∈Q,c q) := by
    have he : (∑ q∈Q,R q)=∑ q∈Q,(E q-(a q+c q)) :=
      Finset.sum_congr rfl (fun q hq=>by simp [R,hq])
    rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    ring
  rw [hmEq,(hA.add hC).tsum_add hR,hA.tsum_add hC,hRT,hRE,hA']
  change _≤(∑ q∈Q,E q)+(_-∑ q∈Q,a q)+(_-∑ q∈Q,c q)
  linarith

#print axioms pratt_label_depth_relative_total_mass
#print axioms pratt_label_depth_joint_fiber_dom
#print axioms pratt_label_depth_joint_all_tail_bound
end
end Pratt
