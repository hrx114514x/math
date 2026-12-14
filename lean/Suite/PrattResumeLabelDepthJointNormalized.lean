import Suite.PrattResumeLabelDepthJointSource
import Suite.PrattResumeLabelDepthNormalizeL1
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelDepthNormalizedJointError (c : ℕ→ℝ) (T : ℝ) (p : ℕ) : ℝ :=
    ∑' q,∑' j,|prattLabelDepthRelativeOccurrence p q j/(labelCost (fun _=>1) p/Real.log (p:ℝ))-
       (c q/(∑' r,c r))*prattLabelPoisson T j|

theorem pratt_label_depth_normalized_joint_pointwise (c : ℕ→ℝ)
    (hc : ∀ q,0≤c q) (hC : Summable c) (hC₁ : 0<∑' q,c q)
    (T : ℝ) (hT : 0≤T) (p : ℕ) (hp : p.Prime) :
    prattLabelDepthNormalizedJointError c T p≤
      (2/(∑' q,c q))*(∑' q,prattLabelDepthJointFiberError c T p q) := by
  let a (w : ℕ×ℕ) := prattLabelDepthRelativeOccurrence p w.1 w.2
  let b (w : ℕ×ℕ) := c w.1*prattLabelPoisson T w.2
  let S := labelCost (fun _=>1) p/Real.log (p:ℝ)
  let C := ∑' q,c q
  have hS : 0<S := by
    have hnil : ([]:List ℕ)∈prattDownWords p := by
      by_cases H : p≤2
      · rw [prattDownWords,if_pos H]
        exact Finset.mem_singleton.mpr rfl
      · rw [prattDownWords_step p (lt_of_not_ge H)]
        exact Finset.mem_insert_self _ _
    have h1 : 0<labelCost (fun _=>1) p := by
      rw [←pratt_down_words_label_sum]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast Finset.card_pos.mpr ⟨[],hnil⟩
    exact div_pos h1 (Real.log_pos (by exact_mod_cast hp.one_lt))
  have ha (w : ℕ×ℕ) : 0≤a w := div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hb (w : ℕ×ℕ) : 0≤b w :=
    mul_nonneg (hc w.1) ((pratt_label_depth_poisson_mass T hT).1 w.2)
  have hA (q : ℕ) : (∑' j,a (q,j))=prattLabelRelativeOccurrence p q :=
    (pratt_label_depth_joint_fiber p q).2
  have hB (q : ℕ) : (∑' j,b (q,j))=c q := by
    change (∑' j,c q*prattLabelPoisson T j)=c q
    rw [tsum_mul_left,(pratt_label_depth_poisson_hasSum T).tsum_eq,mul_one]
  have hAS : Summable a :=
    (summable_prod_of_nonneg ha).mpr ⟨fun q=>(pratt_label_depth_joint_fiber p q).1,
      by simpa only [hA] using (pratt_label_depth_relative_total_mass p).1⟩
  have hBS : Summable b :=
    (summable_prod_of_nonneg hb).mpr ⟨fun q=> by
      change Summable (fun j=>c q*prattLabelPoisson T j)
      exact (pratt_label_depth_poisson_hasSum T).summable.mul_left (c q),
      by simpa only [hB] using hC⟩
  have hAP : (∑' w,a w)=S := by
    rw [hAS.tsum_prod]
    simp only [hA,S,(pratt_label_depth_relative_total_mass p).2]
  have hBP : (∑' w,b w)=C := by rw [hBS.tsum_prod]; simp only [hB,C]
  have hPosA : 0<∑' w,a w := by rwa [hAP]
  have hPosB : 0<∑' w,b w := by rwa [hBP]
  have H := pratt_label_depth_normalize_l1 a b ha hb hAS hBS hPosA hPosB
  rw [hAP,hBP] at H
  let F (w : ℕ×ℕ) := |a w/S-b w/C|
  let G (w : ℕ×ℕ) := |a w-b w|
  have hF : Summable F := Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun w=>by
    have hC₀ : 0≤C := hC₁.le
    have he (x : ℝ) (hx : 0≤x) := abs_of_nonneg hx
    change |a w/S-b w/C|≤a w/S+b w/C
    exact (abs_sub _ _).trans_eq (by rw [he _ (div_nonneg (ha w) hS.le),
      he _ (div_nonneg (hb w) hC₀)]))
    ((hAS.div_const S).add (hBS.div_const C))
  have hG : Summable G := Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun w=>by
    simpa only [G,abs_of_nonneg (ha w),abs_of_nonneg (hb w)] using abs_sub (a w) (b w)) (hAS.add hBS)
  change (∑' w,F w)≤(2/C)*(∑' w,G w) at H
  rw [hF.tsum_prod,hG.tsum_prod] at H
  unfold prattLabelDepthNormalizedJointError
  have he (q j : ℕ) : (c q*prattLabelPoisson T j)/C=(c q/C)*prattLabelPoisson T j := by ring
  simpa only [F,G,a,b,C,S,prattLabelDepthJointFiberError,he] using H

theorem pratt_labels_depth_joint_normalized_source (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hc : ∀ q,0≤c q) (hC : Summable c) (hC₁ : 0<∑' q,c q)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) :
    Tendsto (fun x : ℝ=>
      (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),
        prattLabelDepthNormalizedJointError c (Real.log (Real.log x)) p)/
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 0) := by
  have hJ := (pratt_labels_depth_joint_source H c hc hC hTc).const_mul (2/(∑' q,c q))
  simp only [mul_zero] at hJ
  apply squeeze_zero' (Eventually.of_forall (fun _=>div_nonneg (Finset.sum_nonneg (fun _ _=>
    tsum_nonneg (fun _=>tsum_nonneg (fun _=>abs_nonneg _)))) (Nat.cast_nonneg _))) ?_ hJ
  have hT := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hT.eventually (eventually_ge_atTop (0:ℝ))] with x ht
  let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let T := Real.log (Real.log x)
  have hPt (p : ℕ) (hp : p∈P) := pratt_label_depth_normalized_joint_pointwise c hc hC hC₁ T ht p
    (Finset.mem_filter.mp hp).2
  have h := Finset.sum_le_sum hPt
  rw [←Finset.mul_sum] at h
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring)

#print axioms pratt_label_depth_normalized_joint_pointwise
#print axioms pratt_labels_depth_joint_normalized_source
end
end Pratt
