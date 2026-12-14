import Suite.PrattResumeHeightMainTheorem

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_typical_upper_reciprocal_mass (σ M Q₀ : ℕ) (t δ C D : ℝ)
    (E : ℕ→Finset ℕ)
    (ht : 1<t) (hδ : 0<δ) (hM : 2≤M) (hL : 1≤Real.log (M:ℝ)) (hC : 1≤C) (hD : 0<D)
    (T : ℝ) (hT : T=Real.log (Real.log (M:ℝ))) (hT4 : 4≤T) (hTL : 1≤Real.log T)
    (hLow : C*Real.log T≤T) (hCutQ : 2*Q₀≤Pratt.prattSourceCutoff C T)
    (hParam1 : D+σ+3≤(δ/2)*C/4) (hParam2 : D+σ+3≤C*Real.log t)
    (hE : ∀ Q≥Q₀, ((E Q).card:ℝ)≤6*(Q:ℝ)*Real.exp
      (-δ*Real.log (Q:ℝ)/(2*Real.log (Real.log (Q:ℝ)))))
    (hRow : let G := Pratt.prattCanonicalGood M Q₀ E;
      ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,Pratt.prattGoodPath G q w) →
        ∑ w∈W,Pratt.prattTiltedWord σ t q w≤2*Real.sqrt (Real.log (q:ℝ))) :
    let Y := Pratt.prattSourceCutoff C T
    let J := Pratt.prattSourceDepth C T
    let G := Pratt.prattCanonicalGood M Q₀ E
    let B := Pratt.prattExceptionalTop M (Pratt.prattRealExceptionalRoots Y M Q₀ E) G ∪
      Pratt.prattDeepGoodTop Y J M G
    (∑ p∈B.filter (fun p=>2≤p ∧ p≤M),1/(p:ℝ))≤94/(Real.log (M:ℝ))^D := by
  intro Y J G B
  let X := Pratt.prattRealExceptionalRoots Y M Q₀ E
  let Bad := Pratt.prattExceptionalTop M X G
  let Good := Pratt.prattDeepGoodTop Y J M G
  obtain ⟨hY4,hY,_⟩ := Pratt.pratt_source_cutoff_bounds C T hC hT4 hTL
  have hG (q : ℕ) (hq : G q) : q.Prime ∧ q≤M := ⟨hq.1,hq.2.1⟩
  have hBad := Pratt.pratt_actual_exceptional_top_weight σ M X G t ht.le hM
    (fun q hq => (Finset.mem_filter.mp hq).2.1.one_lt) hG hRow
  have hGood := Pratt.pratt_actual_deep_good_top_weight σ Y J M G t ht.le hM hY4 hG hRow
  have hR := Pratt.pratt_real_exceptional_roots_weight σ Y M Q₀ E C T δ hY4 hCutQ
    hL hC hT4 hTL hLow hδ hY hE
  have hUpper := hBad.trans (mul_le_mul_of_nonneg_left hR
    (show 0≤1+2*(Real.log (M:ℝ))^(1/2:ℝ)*(1+Real.log (M:ℝ)) by
      have hL' : 0≤Real.log (M:ℝ) := by linarith
      positivity))
  have hJ0 : C*T≤(J:ℝ) := (Pratt.pratt_source_depth_bounds C T (by positivity)).1
  have hJ : C*Real.log (Real.log (M:ℝ))≤(J:ℝ) := by rw [←hT]; exact hJ0
  have H := Pratt.pratt_actual_endpoint_numeric σ M J (B.filter (fun p=>2≤p ∧ p≤M)) Bad Good D (δ/2) C t 18
    hM hL hD (by norm_num) ht.le hJ hParam1 hParam2
    (fun p hp=>(Finset.mem_filter.mp hp).2) (Finset.filter_subset _ _)
    (by simpa only [←hT] using hUpper) hGood
  norm_num at H
  simpa only [one_div] using H.2

#print axioms source_typical_upper_reciprocal_mass
end
end QuantitativePratt
