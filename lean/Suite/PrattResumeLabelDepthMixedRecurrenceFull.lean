import Suite.PrattResumeLabelDepthMixedRecurrence
import Suite.PrattResumeLabelMixedEqualPrime
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2300000

/-- Actual Eq. (depthrec), with every ordered prime pair retained as in the
source, generalized to arbitrary two depth frequencies and real labels. -/
theorem pratt_labels_depth_full_renewal (H : PrattLabelsExternalH)
    (a d : ℝ) (ha : 0<a) (ha' : a<1/2) (hd : 1-a<d) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ (z w : ℂ),‖z‖≤1→‖w‖≤1→
      ∀ g h : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      let G := prattLabelDepthGenerating z g
      let F := prattLabelDepthGenerating w h
      let Y (p : ℕ) := G p*star (F p)
      ‖prattLabelDepthMean Y u-
        (z*star w)*((prattLabelDepthPrimitive Y u+
          prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊ G F)/(u:ℂ))‖≤K*u^d := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_mixed_renewal H a d ha ha' hd
  obtain ⟨L,hL,HL⟩:=pratt_label_mixed_equal_prime_bound B hB
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [HK,eventually_ge_atTop (1:ℝ)] with u HK hu
  intro z w hz hw g h hg hh
  let G := prattLabelDepthGenerating z g
  let F := prattLabelDepthGenerating w h
  let Y (p : ℕ) := G p*star (F p)
  let M := prattLabelDepthMean Y u
  let T := prattLabelDepthPrimitive Y u
  let O := prattLabelComplexOffDiagonalModel ⌊Real.exp u⌋₊ G F
  let A := prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊ G F
  let b := z*star w
  have hU : 0<u := by linarith
  have hd₀ : 0≤d := by linarith
  have hP : 1≤u^d := Real.one_le_rpow hu hd₀
  have hb : ‖b‖≤1 := by
    unfold b
    rw [norm_mul,norm_star]
    exact (mul_le_mul hz hw (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hF (q : ℕ) (hq : q.Prime) : ‖F q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound w hw h hh q hq).trans (pratt_label_vertices_log_upper q hq)
  have hAO : ‖A-O‖≤L := HL _ G F hG hF
  have hE : ‖b*((A-O)/(u:ℂ))‖≤L := by
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU.le]
    exact (mul_le_mul hb ((div_le_div_of_nonneg_right hAO hU.le).trans (div_le_self hL.le hu))
      (by positivity) zero_le_one).trans_eq (one_mul L)
  have hNow : ‖M-b*((T+O)/(u:ℂ))‖≤K*u^d := HK z w hz hw g h hg hh
  have he : M-b*((T+A)/(u:ℂ))=(M-b*((T+O)/(u:ℂ)))-b*((A-O)/(u:ℂ)) := by ring
  change ‖M-b*((T+A)/(u:ℂ))‖≤_
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add hNow hE).trans ?_)
  have hh := le_mul_of_one_le_right hL.le hP
  nlinarith only [hh]

/-- Literal unit-frequency version of the manuscript's Eq. (depthrec). -/
theorem pratt_labels_depth_square_renewal (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ z : ℂ,‖z‖=1→
      ∀ g : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1) →
      let G := prattLabelDepthGenerating z g
      let Y (p : ℕ) := ((‖G p‖^2:ℝ):ℂ)
      ‖prattLabelDepthMean Y u-
        (prattLabelDepthPrimitive Y u+
          prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊ G G)/(u:ℂ)‖≤K*u^(3/5:ℝ) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_full_renewal H (9/20) (3/5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [HK] with u HH
  intro z hz g hg
  have he (v : ℂ) : v*star v=((‖v‖^2:ℝ):ℂ) := by
    change v*(starRingEnd ℂ) v=_
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hZ : z*star z=1 := by rw [he,hz]; norm_num
  simpa only [hZ,one_mul,he] using HH z z hz.le hz.le g g hg hg

#print axioms pratt_labels_depth_full_renewal
#print axioms pratt_labels_depth_square_renewal
end
end Pratt
