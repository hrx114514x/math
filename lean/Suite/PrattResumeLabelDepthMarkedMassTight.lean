import Suite.PrattResumeLabelDepthMarkedAbelGeneric
import Suite.PrattResumeLabelDepthMarkedMassMarginal
import Suite.PrattResumeLabelDepthMarkedTightness
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_depth_prime_range_exact (u : ℝ) :
    (Finset.range (⌊Real.exp u⌋₊+1)).filter Nat.Prime=prattLabelExpPrimeCut u := by
  ext p
  simp only [Finset.mem_filter,Finset.mem_range,prattLabelExpPrimeCut,Finset.mem_Icc]
  constructor
  · rintro ⟨h,hP⟩
    exact ⟨⟨hP.one_lt.le,by omega⟩,hP⟩
  · rintro ⟨⟨_,h⟩,hP⟩
    exact ⟨by omega,hP⟩

theorem pratt_label_depth_empirical_second_moment_all_ranges (B : ℕ→ℝ)
    (hB : ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,prattLabelDepthMeanSquare B u≤K) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,
      (∑ q∈(Finset.range n).filter Nat.Prime,(B q)^2)≤
        C*((Finset.range n).filter Nat.Prime).card := by
  obtain ⟨K,hK,hB⟩:=hB
  obtain ⟨u₀,hu₀⟩:=eventually_atTop.mp hB
  let n₀ : ℕ := ⌈Real.exp u₀⌉₊+3
  let C₀ : ℝ := ∑ q∈(Finset.range n₀).filter Nat.Prime,(B q)^2
  let C := max K C₀
  have hC : 0<C := hK.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro n
  let S := (Finset.range n).filter Nat.Prime
  change (∑ q∈S,(B q)^2)≤C*S.card
  by_cases hn : n<n₀
  · by_cases hs : S.Nonempty
    · have hc : (1:ℝ)≤S.card := by exact_mod_cast Finset.one_le_card.mpr hs
      have hS : S⊆(Finset.range n₀).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.range_mono hn.le)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun q _ _=>sq_nonneg _)).trans
        ((le_max_right K C₀).trans (le_mul_of_one_le_right hC.le hc))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  · have hn' : n₀≤n := le_of_not_gt hn
    have hn₁ : 0<n-1 := by unfold n₀ at hn'; omega
    let v := Real.log ((n-1:ℕ):ℝ)
    have he : Real.exp v=((n-1:ℕ):ℝ) := Real.exp_log (by exact_mod_cast hn₁)
    have hv : u₀≤v := by
      apply Real.exp_le_exp.mp
      rw [he]
      exact (Nat.le_ceil (Real.exp u₀)).trans (by exact_mod_cast (show ⌈Real.exp u₀⌉₊≤n-1 by
        unfold n₀ at hn'; omega))
    have hS : prattLabelExpPrimeCut v=S := by
      rw [←pratt_label_depth_prime_range_exact,he,Nat.floor_natCast,Nat.sub_add_cancel (by omega : 1≤n)]
    specialize hu₀ v hv
    unfold prattLabelDepthMeanSquare at hu₀
    rw [hS] at hu₀
    by_cases hs : S.Nonempty
    · have hc : (0:ℝ)<S.card := by exact_mod_cast hs.card_pos
      exact ((div_le_iff₀ hc).mp hu₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem pratt_label_depth_marked_weighted_second_moment (B : ℕ→ℝ)
    (hB : ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,prattLabelDepthMeanSquare B u≤K) :
    ∃ C : ℝ,0<C ∧ ∀ v : ℝ, 1≤v →
      (∑ q∈prattLabelExpPrimeCut v,(Real.log (q:ℝ)/((q:ℝ)-1))*(B q)^2)≤C*v := by
  obtain ⟨K,hK,H⟩:=pratt_label_depth_empirical_second_moment_all_ranges B hB
  let J := prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))
  have hJ : 0≤J := by
    unfold J
    exact add_nonneg pratt_label_mertens_error_nonneg
      (mul_nonneg (by norm_num) (tsum_nonneg (fun _=>by positivity)))
  refine ⟨K*(1+J),by positivity,?_⟩
  intro v hv
  let n := ⌊Real.exp v⌋₊+1
  let f (q : ℕ) : ℝ := if q.Prime then (B q)^2 else 0
  let g (q : ℕ) : ℝ := if q.Prime then 1 else 0
  let w := prattLabelMarkedLogWeight
  have hFG (m : ℕ) : (∑ q∈Finset.range m,f q)≤K*(∑ q∈Finset.range m,g q) := by
    unfold f g
    rw [←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact H m
  have hAB := pratt_label_marked_abel_dominates f g w K
    (fun j=>(pratt_label_marked_log_weight_pos j).le) pratt_label_marked_log_weight_antitone hFG n
  have hL (A : ℕ→ℝ) :
      (∑ q∈Finset.range n,w q*(if q.Prime then A q else 0))=
      ∑ q∈prattLabelExpPrimeCut v,(Real.log (q:ℝ)/((q:ℝ)-1))*A q := by
    simp_rw [mul_ite,mul_zero,←Finset.sum_filter]
    rw [show (Finset.range n).filter Nat.Prime=prattLabelExpPrimeCut v from
      pratt_label_depth_prime_range_exact v]
    apply Finset.sum_congr rfl
    intro q hq
    rw [show w q=prattLabelMarkedLogWeight q from rfl,pratt_label_marked_log_weight_exact q ((Finset.mem_filter.mp hq).2.two_le)]
  change (∑ q∈Finset.range n,w q*(if q.Prime then (B q)^2 else 0))≤
      K*(∑ q∈Finset.range n,w q*(if q.Prime then 1 else 0)) at hAB
  rw [hL (fun q=>(B q)^2),hL (fun _=>1)] at hAB
  simp only [mul_one] at hAB
  exact hAB.trans (mul_le_mul_of_nonneg_left (show
    (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))≤(1+J)*v by
      have h := (abs_le.mp (pratt_label_marked_log_mass_prefix v hv)).2
      change (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))-v≤J at h
      have hA : (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))≤v+J := by linarith only [h]
      have hB : J≤J*v := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hJ
      exact hA.trans ((add_le_add_left hB v).trans_eq (by ring))) hK.le |>.trans_eq (by ring))

theorem pratt_labels_depth_marked_mass_second_moment (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) (hc : 0<∑' q,c q) :
    ∃ C : ℝ,0<C ∧ ∀ v : ℝ,1≤v →
      (∑ q∈prattLabelExpPrimeCut v,(Real.log (q:ℝ)/((q:ℝ)-1))*
        (prattLabelNormalizedPathLength (∑' q,c q) q)^2)≤C*v := by
  apply pratt_label_depth_marked_weighted_second_moment
  obtain ⟨K,hK,hB⟩:=pratt_labels_depth_marked_second_moment_tight H c hTc hc
  exact ⟨K,hK,hB.mono (fun _ h=>h.1)⟩

#print axioms pratt_labels_depth_marked_mass_second_moment
end
end Pratt
