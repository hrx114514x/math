import Suite.PrattResumeLabelCenteredChildDyad
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem pratt_labels_centered_actual_dyad (H : PrattLabelsExternalH)
    (a B β d ν δ : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 0≤B)
    (hβ : 0≤β) (hβ' : β<1) (hd : 0<d) (hν : 0<ν) (hδ : 0<δ)
    (hGap : 1-a-β/2<d) (hGap' : (1-β)/2<d) :
    ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ (g : ℕ→ℝ) (c u : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→U≤u →
        Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
        (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) →
        let Y := prattLabelCentered g c
        (∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,Y p^2)≤
          (1+ν)*((X:ℝ)/U*prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)
            +ν*(X:ℝ)*(prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+U)^d))+
          δ*(X:ℝ)*U^d := by
  have hI := pratt_labels_centered_child_dyad H a B β d ν (δ/(2*(1+ν))) ha ha' hB hβ hβ' hd hν
    (by positivity) hGap hGap'
  obtain ⟨K,hK,HK⟩:=pratt_label_centered_forcing_square_bound 8 (by norm_num)
  have hA := pratt_label_absorb_real_power 0 d ((1+1/ν)*(2*K)) (δ/2)
    hd (by positivity) (by positivity)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hI,hLog.eventually hA,eventually_ge_atTop (2:ℕ)] with X hI hA hX
  dsimp only
  intro g c u hg hc hu hCv hM
  let U := Real.log (X:ℝ)
  let Y := prattLabelCentered g c
  let P := (Finset.Icc (X+1) (2*X)).filter Nat.Prime
  let F (p : ℕ) := g p-c*prattLabelLogLoss p
  let S (p : ℕ) := ∑ q∈children p,Y q
  have hForc : (∑ p∈P,F p^2)≤2*K*(X:ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t:=(Finset.Icc 2 (2*X)).filter Nat.Prime) ?_
      (fun p _ _=>sq_nonneg _)).trans ?_
    · intro p hp
      obtain ⟨hp,hpP⟩:=Finset.mem_filter.mp hp
      obtain ⟨h₁,h₂⟩:=Finset.mem_Icc.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h₂⟩,hpP⟩
    · have hh := HK (2*X) g c hg hc
      push_cast at hh
      exact hh.trans_eq (by ring)
  have hSq (p : ℕ) (hp : p∈P) :
      Y p^2≤(1+ν)*(S p)^2+(1+1/ν)*(F p)^2 := by
    have hPL := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hh := pratt_label_centered_recursion g c (p:=p) (by omega)
    change Y p=S p+F p at hh
    rw [hh]
    have H := sq_nonneg (ν*S p-F p)
    apply (mul_le_mul_left hν).mp
    field_simp [hν.ne']
    nlinarith only [H]
  have hl := hI g c u hg hc hu hCv hM
  change ((1+1/ν)*(2*K))*U^(0:ℝ)≤(δ/2)*U^d at hA
  rw [Real.rpow_zero,mul_one] at hA
  have hRem : (1+1/ν)*(2*K*(X:ℝ))≤(δ/2)*(X:ℝ)*U^d := by
    calc
      _ = (X:ℝ)*((1+1/ν)*(2*K)) := by ring
      _ ≤ (X:ℝ)*((δ/2)*U^d) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ = _ := by ring
  change (∑ p∈P,Y p^2)≤_
  calc
    _ ≤ ∑ p∈P,((1+ν)*(S p)^2+(1+1/ν)*(F p)^2) := Finset.sum_le_sum hSq
    _ = (1+ν)*(∑ p∈P,(S p)^2)+(1+1/ν)*(∑ p∈P,(F p)^2) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ (1+ν)*((X:ℝ)/U*prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)
            +ν*(X:ℝ)*(prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+U)^d)
              +(δ/(2*(1+ν)))*(X:ℝ)*U^d)+(δ/2)*(X:ℝ)*U^d :=
      add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
        ((mul_le_mul_of_nonneg_left hForc (by positivity)).trans hRem)
    _ = _ := by
      have h : 1+ν≠0 := by positivity
      field_simp [h]
      <;> ring

#print axioms pratt_labels_centered_actual_dyad
end
end Pratt
