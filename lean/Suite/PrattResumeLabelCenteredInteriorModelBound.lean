import Suite.PrattResumeLabelCenteredInteriorModel
import Suite.PrattResumeLabelCenteredInnerCancel
import Suite.PrattResumeLabelCenteredAbsPrefix
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_labels_centered_interior_model_bound (H : PrattLabelsExternalH)
    (a B β : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 0≤B)
    (hβ : 0≤β) (hβ' : β<1) :
    ∃ K : ℝ,0<K ∧ ∀ (X : ℕ), 0<X →
      let U := Real.log (X:ℝ)
      1≤U → ∀ (g : ℕ→ℝ) (c : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→
        Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
        (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) →
        |prattLabelTriangularOffDiag (prattLabelCentered g c) (prattLabelInteriorNatCut X)|≤
          K*(1+U)^(2-a-β/2) := by
  obtain ⟨A,hA,HA⟩:=pratt_labels_centered_integer_cancellation H a ha ha'
  obtain ⟨D,hD,HD⟩:=pratt_label_centered_abs_prefix B β hB hβ hβ'
  have hE : 0≤prattLabelCenteredSquareError := by unfold prattLabelCenteredSquareError; positivity
  refine ⟨A*D+prattLabelCenteredSquareError,add_pos_of_pos_of_nonneg (mul_pos hA hD) hE,?_⟩
  intro X hX U hU g c hg hc hT hM
  let Y := prattLabelCentered g c
  let N := prattLabelInteriorNatCut X
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hX₀ : 0<(X:ℝ) := by exact_mod_cast hX
  have hUn : 0≤U := by linarith
  have hBase : 1≤1+U := by linarith
  have hα : 0≤1-a := by linarith
  have hβ₀ : 0≤1-β/2 := by linarith
  have hE₀ : 0≤2-a-β/2 := by linarith
  have hMdl (q : ℕ) (hq : q∈P) :
      |prattLabelPrimeChildModel (N/q) Y|≤A*(1+U)^(1-a) := by
    have hL : 0≤Real.log ((N/q:ℕ):ℝ) := by
      by_cases h : N/q=0
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero h : 1≤N/q))
    have hL' : Real.log ((N/q:ℕ):ℝ)≤U := by
      by_cases h : N/q=0
      · simpa [h] using hUn
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
          (by exact_mod_cast (Nat.div_le_self N q).trans (pratt_label_interior_natcut_le X))
    exact (HA g c hg hc hT (N/q)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hα) hA.le)
  have hS : (∑ q∈P,|Y q|/((q:ℝ)-1))≤D*(1+U)^(1-β/2) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (s:=P) (t:=prattLabelExpPrimeCut U) ?_ ?_)
      (HD g c hg hc hM U hUn)
    · intro q hq
      obtain ⟨hq,hp⟩:=Finset.mem_filter.mp hq
      obtain ⟨hq₀,hqU⟩:=Finset.mem_Icc.mp hq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hq₀,?_⟩,hp⟩
      change q≤⌊Real.exp (Real.log (X:ℝ))⌋₊
      rw [Real.exp_log hX₀,Nat.floor_natCast]
      exact hqU.trans (pratt_label_interior_natcut_le X)
    · intro q hq hq'
      have hh : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      exact div_nonneg (abs_nonneg _) (by linarith)
  refine (pratt_label_triangular_centered_model g hg c hc N _ hMdl).trans ?_
  calc
    _ ≤ (A*(1+U)^(1-a))*(D*(1+U)^(1-β/2))+prattLabelCenteredSquareError :=
      add_le_add_right (mul_le_mul_of_nonneg_left hS (by positivity)) _
    _ = (A*D)*(1+U)^(2-a-β/2)+prattLabelCenteredSquareError := by
      calc
        _ = (A*D)*((1+U)^(1-a)*(1+U)^(1-β/2))+prattLabelCenteredSquareError := by ring
        _ = _ := by rw [←Real.rpow_add (by positivity : 0<1+U)]; congr 3; ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add_left
        (le_mul_of_one_le_right hE (Real.one_le_rpow hBase hE₀)) _

#print axioms pratt_labels_centered_interior_model_bound
end
end Pratt
