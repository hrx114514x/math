import Suite.PrattResumeLabelCenteredInteriorErrorPower
import Suite.PrattResumeLabelCenteredInteriorModelBound
import Suite.PrattResumeLabelCenteredAbsorb
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2700000

theorem pratt_labels_centered_interior_dyad (H : PrattLabelsExternalH)
    (a B β d δ : ℝ) (ha : 0<a) (ha' : a<1/2) (hB : 0≤B)
    (hβ : 0≤β) (hβ' : β<1) (hd : 0<d) (hδ : 0<δ)
    (hGap : 1-a-β/2<d) :
    ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
      ∀ (g : ℕ→ℝ) (c : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→
        Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
        (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) →
        let Y := prattLabelCentered g c
        (∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
          ∑ z∈((children p×ˢchildren p).filter
             (fun z=>prattLabelPairDivisor z.1 z.2∈prattLabelSourceCutoff X)),Y z.1*Y z.2)≤
          (X:ℝ)/U*prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)+
          δ*(X:ℝ)*U^d := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_centered_marked_interior H a 1 ha ha' (by norm_num)
  obtain ⟨A,hA,HA⟩:=pratt_label_centered_interior_error_power B β hB hβ hβ'
  obtain ⟨M,hM,HM⟩:=pratt_labels_centered_interior_model_bound H a B β ha ha' hB hβ hβ'
  let e := 1-a-β/2
  let b := 2-a-β/2
  have hb : 0≤b := by unfold b; linarith
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ := pratt_label_absorb_real_power (-1) d K (δ/3) (by linarith) hK.le (by positivity)
  have h₂ := pratt_label_absorb_real_power_log e d (K*A) (δ/3) hGap (by positivity) (by positivity)
  have h₃ := pratt_label_absorb_real_power e d (M*2^b) (δ/3) hGap (by positivity) (by positivity)
  filter_upwards [HK,hLog.eventually h₁,hLog.eventually h₂,hLog.eventually h₃,
    hLog.eventually (eventually_ge_atTop (4:ℝ)),eventually_ge_atTop (1:ℕ)] with X HX H₁ H₂ H₃ hU hX
  dsimp only
  intro g c hg hc hT hPow
  let Y := prattLabelCentered g c
  let W := prattLabelInteriorSquareWeight X Y
  let U := Real.log (X:ℝ)
  change 4≤U at hU
  have hU₀ : 0<U := by linarith
  have hNat : 0<X := by omega
  have hX₀ : 0≤(X:ℝ) := Nat.cast_nonneg _
  let S := ∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,
    ∑ z∈((children p×ˢchildren p).filter
      (fun z=>prattLabelPairDivisor z.1 z.2∈prattLabelSourceCutoff X)),Y z.1*Y z.2
  let P := prattLabelPrimeChildModel (prattLabelInteriorNatCut X) (fun q=>Y q^2)
  let T := prattLabelTriangularOffDiag Y (prattLabelInteriorNatCut X)
  let R := ∑ d∈prattLabelSourceCutoff X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d))
  have hK' := HX g c hg hc
  change |S-(X:ℝ)/U*(∑ d∈prattLabelSourceCutoff X,W d/(d.totient:ℝ))|≤
    K*((X:ℝ)*U^(-(1:ℝ))+(X:ℝ)*U^(-a)*R) at hK'
  rw [pratt_label_interior_model_exact X Y] at hK'
  change |S-(X:ℝ)/U*(P+T)|≤_ at hK'
  have hR : R≤A*U^(1-β/2)*(1+Real.log U) := HA X hNat hU g c hg hc hPow
  have hTerm₁ : K*(X:ℝ)*U^(-(1:ℝ))≤(δ/3)*(X:ℝ)*U^d := by
    change K*U^(-(1:ℝ))≤(δ/3)*U^d at H₁
    calc
      _ = (X:ℝ)*(K*U^(-(1:ℝ))) := by ring
      _ ≤ (X:ℝ)*((δ/3)*U^d) := mul_le_mul_of_nonneg_left H₁ hX₀
      _ = _ := by ring
  have hTerm₂ : K*((X:ℝ)*U^(-a)*R)≤(δ/3)*(X:ℝ)*U^d := by
    change K*A*U^e*(1+Real.log U)≤(δ/3)*U^d at H₂
    calc
      _ ≤ K*((X:ℝ)*U^(-a)*(A*U^(1-β/2)*(1+Real.log U))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by positivity)) hK.le
      _ = (X:ℝ)*(K*A*(U^(-a)*U^(1-β/2))*(1+Real.log U)) := by ring
      _ = (X:ℝ)*(K*A*U^e*(1+Real.log U)) := by
        rw [←Real.rpow_add hU₀,show -a+(1-β/2)=e by dsimp [e]; ring]
      _ ≤ (X:ℝ)*((δ/3)*U^d) := mul_le_mul_of_nonneg_left H₂ hX₀
      _ = _ := by ring
  have hTerm₃ : (X:ℝ)/U*T≤(δ/3)*(X:ℝ)*U^d := by
    change M*2^b*U^e≤(δ/3)*U^d at H₃
    have hAbs : |T|≤M*(1+U)^b := HM X hNat (by linarith) g c hg hc hT hPow
    have hAbs' : |T|≤M*(2^b*U^b) := hAbs.trans (mul_le_mul_of_nonneg_left (by
      rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) hU₀.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hb) hM.le)
    calc
      _ ≤ (X:ℝ)/U*(M*(2^b*U^b)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hAbs') (by positivity)
      _ = (X:ℝ)*(M*2^b*(U^(-(1:ℝ))*U^b)) := by
        rw [div_eq_mul_inv,Real.rpow_neg hU₀.le,Real.rpow_one]
        ring
      _ = (X:ℝ)*(M*2^b*U^e) := by
        rw [←Real.rpow_add hU₀,show -(1:ℝ)+b=e by dsimp [e,b]; ring]
      _ ≤ (X:ℝ)*((δ/3)*U^d) := mul_le_mul_of_nonneg_left H₃ hX₀
      _ = _ := by ring
  have hT' := (le_abs_self (S-(X:ℝ)/U*(P+T))).trans hK'
  change S≤(X:ℝ)/U*P+δ*(X:ℝ)*U^d
  linarith only [hT',hTerm₁,hTerm₂,hTerm₃]

#print axioms pratt_labels_centered_interior_dyad
end
end Pratt
