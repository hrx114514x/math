import Suite.PrattResumeLabelRenewalMass
import Suite.PrattResumeLabelCenteredActualDyadFull
import Suite.PrattResumeLabelCenteredDyadCumulativeScaled
import Suite.PrattResumeLabelCenteredSquareBudget
namespace Pratt
open Filter MeasureTheory
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 3500000

theorem pratt_labels_centered_global_recurrence (H : PrattLabelsExternalH)
    (a B β d ν ℓ : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 0≤B)
    (hβ : 0≤β) (hβ' : β<1) (hd : 0<d) (hν : 0<ν)
    (hℓ : 0<ℓ) (hℓ' : ℓ<1) (hGap : 1-a-β/2<d) (hGap' : (1-β)/2<d) :
    ∃ K : ℝ,0≤K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ (g : ℕ→ℝ) (c : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→
        Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
        (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) →
        let A := prattLabelCenteredActualMoment g c
        A u≤ ((1+ν)/ℓ)/u*(∫ t in (0:ℝ)..u,A t)+
          ((1+ν)*ν)*prattLabelMomentEnvelope A d u*(1+u)^d+K*(1+u)^d := by
  let C := 2/Real.log 2+8
  have hC : 0<C := by unfold C; positivity
  obtain ⟨D,hD,HD⟩:=pratt_label_centered_base_moment
  let E := prattLabelCenteredSquareError
  have hE : 0≤E := by unfold E prattLabelCenteredSquareError; positivity
  let A₀ := (1+ν)/ℓ
  have hA₀ : 0<A₀ := by unfold A₀; positivity
  let K := A₀*(2*D+E)+3
  have hK : 0≤K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  have hScale := pratt_label_scaled_half_cumulative ℓ (C^2) hℓ hℓ' (sq_nonneg C)
  obtain ⟨N₀,HN₀⟩:=eventually_atTop.mp
    (pratt_labels_centered_actual_dyad H a B β d ν 1 ha ha' hB hβ hβ' hd hν
      (by norm_num) hGap hGap')
  have hT : Tendsto (fun u : ℝ=>⌈Real.exp (ℓ*u)⌉₊) atTop atTop := by
    apply tendsto_atTop_mono (fun u=>Nat.floor_le_ceil _)
    exact tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hℓ))
  filter_upwards [hScale,hT.eventually (eventually_ge_atTop (max N₀ 1)),
    eventually_ge_atTop (1:ℝ)] with u hScale hN hu
  dsimp only
  intro g c hg hc hTL hM
  let N := ⌊Real.exp u⌋₊
  let Y := prattLabelCentered g c
  let A := prattLabelCenteredActualMoment g c
  let f (p : ℕ) := if p.Prime then Y p^2 else 0
  let M := prattLabelPrimeChildModel N (fun q=>Y q^2)
  let S := prattLabelMomentEnvelope A d u
  let W := A₀/u*M+(1+ν)*ν*S*(1+u)^d+(1+u)^d
  have hu₀ : 0<u := by linarith
  have hM₀ : 0≤M := by
    unfold M prattLabelPrimeChildModel
    apply Finset.sum_nonneg
    intro q hq
    have hh : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    exact div_nonneg (sq_nonneg _) (by linarith)
  have hS₀ : 0≤S := by
    unfold S prattLabelMomentEnvelope
    apply Real.sSup_nonneg
    rintro z ⟨v,hv,rfl⟩
    unfold A prattLabelCenteredActualMoment prattLabelRenewalProfile prattLabelExpPrimeSum
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun p hp=>sq_nonneg _)))
      (Real.rpow_nonneg (by linarith [hv.1]) _)
  have hW : 0≤W := by unfold W; positivity
  have hNp : (N:ℝ)≤Real.exp u := Nat.floor_le (by positivity)
  have hPoints (p : ℕ) (hp : p≤N) : f p≤C^2*u^2 := by
    unfold f
    split_ifs with hpP
    · have hp₀ : 0<(p:ℝ) := by exact_mod_cast hpP.pos
      have hpL : Real.log (p:ℝ)≤u := by
        rw [←Real.log_exp u]
        exact Real.log_le_log hp₀ ((Nat.cast_le.mpr hp).trans hNp)
      have hh := (pratt_label_centered_actual_pointwise g c hg hc p hpP).trans
        (mul_le_mul_of_nonneg_left hpL hC.le)
      rw [←sq_abs (Y p),←mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    · positivity
  have hAvg := hScale f W hW hPoints
  have hDy (X : ℕ) (hX : ⌈Real.exp (ℓ*u)⌉₊≤X) (hXN : 2*X≤N) :
      (∑ p∈Finset.Icc (X+1) (2*X),f p)≤(X:ℝ)*W := by
    have hs : max N₀ 1≤X := hN.trans hX
    have hX₀ : 0<(X:ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hs
    let U := Real.log (X:ℝ)
    have hXlog : ℓ*u≤U := by
      rw [←Real.log_exp (ℓ*u)]
      exact Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil (Real.exp (ℓ*u))).trans (Nat.cast_le.mpr hX))
    have hXlog' : U≤u := by
      rw [←Real.log_exp u]
      have h : X≤N := by omega
      exact Real.log_le_log hX₀ ((Nat.cast_le.mpr h).trans hNp)
    have hU₀ : 0<U := (mul_pos hℓ hu₀).trans_le hXlog
    have hNow := HN₀ X ((le_max_left _ _).trans hs) g c u hg hc hXlog' hTL hM
    have hCut : prattLabelInteriorNatCut X≤N := (pratt_label_interior_natcut_le X).trans (by omega)
    have hMdl : prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)≤M := by
      unfold M prattLabelPrimeChildModel
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro q hq
        obtain ⟨Hq,hqp⟩:=Finset.mem_filter.mp hq
        obtain ⟨h₁,h₂⟩:=Finset.mem_Icc.mp Hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,h₂.trans hCut⟩,hqp⟩
      · intro q hq _
        have hh : (2:ℝ)≤q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        exact div_nonneg (sq_nonneg _) (by linarith)
    have hInv : 1/U≤1/(ℓ*u) := one_div_le_one_div_of_le (mul_pos hℓ hu₀) hXlog
    have hD₁ : (1+ν)*((X:ℝ)/U*prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2))≤
        (X:ℝ)*(A₀/u*M) := by
      calc
        _ ≤ (1+ν)*((X:ℝ)/U*M) := by gcongr
        _ ≤ (1+ν)*((X:ℝ)*(1/(ℓ*u))*M) := by
          rw [div_eq_mul_one_div (X:ℝ) U]
          gcongr
        _ = _ := by unfold A₀; ring
    have hD₂ : (1+ν)*(ν*(X:ℝ)*(S*(1+U)^d))≤
        (X:ℝ)*((1+ν)*ν*S*(1+u)^d) := by
      have hR := Real.rpow_le_rpow (by positivity : 0≤1+U) (by linarith : 1+U≤1+u) hd.le
      calc
        _ ≤ (1+ν)*(ν*(X:ℝ)*(S*(1+u)^d)) := by gcongr
        _ = _ := by ring
    have hD₃ : (X:ℝ)*U^d≤(X:ℝ)*(1+u)^d :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU₀.le (by linarith) hd.le) (Nat.cast_nonneg _)
    have hh : (∑ p∈Finset.Icc (X+1) (2*X),f p)=
        ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,Y p^2 := by
      rw [Finset.sum_filter]
    rw [hh]
    change ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,Y p^2≤_ at hNow
    change _≤(X:ℝ)*W
    unfold W
    linarith only [hNow,hD₁,hD₂,hD₃]
  have hAvg' := hAvg hDy
  have hSum : (∑ p∈Finset.Icc 1 N,f p)=∑ p∈prattLabelExpPrimeCut u,Y p^2 := by
    unfold prattLabelExpPrimeCut
    rw [Finset.sum_filter]
  rw [hSum] at hAvg'
  change A u≤W+2 at hAvg'
  have hDg := pratt_label_centered_interior_diagonal_model g hg c u hc hu₀.le
  change M≤A u+(∫ t in (0:ℝ)..u,A t)+E at hDg
  have hBase := HD g hg c hc u hu₀.le
  change A u≤D*(1+u) at hBase
  have hRem : A₀/u*(A u+E)≤A₀*(2*D+E) := by
    have hi : 0≤A₀/u := by positivity
    calc
      _ ≤ A₀/u*(D*(1+u)+E) := mul_le_mul_of_nonneg_left (add_le_add_right hBase _) hi
      _ ≤ A₀/u*((2*D+E)*u) := by
        refine mul_le_mul_of_nonneg_left ?_ hi
        nlinarith only [mul_nonneg hD.le (show 0≤u-1 by linarith),
          mul_nonneg hE (show 0≤u-1 by linarith)]
      _ = _ := by field_simp [hu₀.ne']; ring
  have hDg' := mul_le_mul_of_nonneg_left hDg (show 0≤A₀/u by positivity)
  have hU₁ : 1≤(1+u)^d := Real.one_le_rpow (by linarith) hd.le
  have hFinal := mul_le_mul_of_nonneg_left hU₁ (show 0≤A₀*(2*D+E)+2 by positivity)
  change A u≤A₀/u*(∫ t in (0:ℝ)..u,A t)+((1+ν)*ν)*S*(1+u)^d+K*(1+u)^d
  unfold W at hAvg'
  unfold K
  linarith only [hAvg',hDg',hRem,hFinal]

#print axioms pratt_labels_centered_global_recurrence
end
end Pratt
