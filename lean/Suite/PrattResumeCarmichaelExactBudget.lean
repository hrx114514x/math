import Suite.PrattResumeHeightExactBudget
import Suite.PrattResumePowerTopCover
import Suite.PrattResumeCarmichaelNumericTail

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2400000

theorem pratt_exact_carmichael_budget (σ M Q₀ : ℕ) (t δ C D : ℝ)
    (E : ℕ→Finset ℕ)
    (ht : 1<t) (hδ : 0<δ) (hM : 2≤M) (hL : 1≤Real.log (M:ℝ))
    (hC : 1≤C) (hD : 0<D)
    (T : ℝ) (hT : T=Real.log (Real.log (M:ℝ))) (hT4 : 4≤T) (hTL : 1≤Real.log T)
    (hLow : C*Real.log T≤T) (hCutQ : 2*Q₀≤prattSourceCutoff C T)
    (hParam1 : D+σ+3≤(δ/2)*C/4) (hParam2 : D+σ+3≤C*Real.log t)
    (hParam3 : D+σ+3≤C*Real.log T)
    (hE : ∀ Q≥Q₀, ((E Q).card:ℝ)≤6*(Q:ℝ)*Real.exp
      (-δ*Real.log (Q:ℝ)/(2*Real.log (Real.log (Q:ℝ)))))
    (hRow : let G := prattCanonicalGood M Q₀ E;
      ∀ q,G q→∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w) →
        ∑ w∈W,prattTiltedWord σ t q w≤2*Real.sqrt (Real.log (q:ℝ)))
    (hDeep : let Y:=prattSourceCutoff C T; let J:=prattSourceDepth C T;
      (∑ p∈cutoffCarmichaelDeepTop Y J M,1/(p:ℝ))≤94/(Real.log (M:ℝ))^D) :
    let Y := prattSourceCutoff C T
    let J := prattSourceDepth C T
    ((cutoffCarmichaelIntegerBad Y J M).card:ℝ)≤(M:ℝ)*(203/(Real.log (M:ℝ))^D) := by
  classical
  let Y := prattSourceCutoff C T
  let J := prattSourceDepth C T
  let G := prattCanonicalGood M Q₀ E
  let X := prattRealExceptionalRoots Y M Q₀ E
  let Bad := prattExceptionalTop M X G
  let PG := prattPowerGoodTop Y M G
  let Top := cutoffCarmichaelPowerTop Y M
  let TopBad := Top.filter (fun p=>p∈Bad)
  let TopGood := Top.filter (fun p=>p∉Bad)
  let L := Real.log (M:ℝ)
  let b := 1/((Y:ℝ)-1)+1/(Y:ℝ)
  obtain ⟨hY4,hY,_⟩ := pratt_source_cutoff_bounds C T hC hT4 hTL
  have hG (q : ℕ) (hq : G q) : q.Prime ∧ q≤M := ⟨hq.1,hq.2.1⟩
  have hp (p : ℕ) (hp : p∈Top) : 2≤p ∧ p≤M := ⟨
    (Finset.mem_filter.mp hp).2.1.two_le,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
  have hSplit : Top⊆Bad∪PG :=
    pratt_literal_power_top_cover Y M G X (by omega) hG
      (fun q h1 h2 h3 h4=>Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2⟩,h3,h4⟩)
  have hBad := pratt_actual_exceptional_top_weight σ M X G t ht.le hM
    (fun q hq => (Finset.mem_filter.mp hq).2.1.one_lt) hG hRow
  have hR := pratt_real_exceptional_roots_weight σ Y M Q₀ E C T δ hY4 hCutQ
    hL hC hT4 hTL hLow hδ hY hE
  have hb : 0≤1+2*L^(1/2:ℝ)*(1+L) := by
    have hL' : 0≤L := by linarith
    positivity
  have hUp := hBad.trans (mul_le_mul_of_nonneg_left hR hb)
  have hJ0 : C*T≤(J:ℝ) := (pratt_source_depth_bounds C T (by positivity)).1
  have hJ : C*Real.log (Real.log (M:ℝ))≤(J:ℝ) := by rw [←hT]; exact hJ0
  have hPG1 := pratt_power_good_top_weight σ Y M G t ht.le hY4 (by omega) hG hRow
  have hTop1 : (∑ p∈TopBad,1/(p:ℝ))≤94/L^D := by
    have h01 : (0:ℝ)≤2*L^(1/2:ℝ)*(1+L)/t^J := by
      have H : 0≤L := by linarith
      positivity
    have HH := pratt_actual_endpoint_numeric σ M J TopBad Bad ∅ D (δ/2) C t 18
      hM hL hD (by norm_num) ht.le hJ hParam1 hParam2
      (fun p h => hp p (Finset.mem_filter.mp h).1)
      (by intro p hp; simpa using (Finset.mem_filter.mp hp).2)
      (by simpa only [←hT] using hUp) (by simpa only [Finset.sum_empty] using h01)
    norm_num at HH
    simpa only [one_div,L] using HH.2
  have hTG : TopGood⊆PG := by
    intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_union.mp (hSplit hp)).resolve_left hn
  have hTop2 : (∑ p∈TopGood,1/(p:ℝ))≤L^σ*(2*L^(1/2:ℝ)*(1+L))*b := by
    have hRec := pratt_reciprocal_le_tilted_mass σ M TopGood (fun p h=>hp p (Finset.mem_filter.mp h).1)
    have hW := Finset.sum_le_sum_of_subset_of_nonneg hTG
      (fun q _ _=>pratt_log_tilted_mass_nonneg σ q)
    calc
      _ ≤ L^σ*(∑ p∈TopGood,prattLogWeight σ p) := hRec
      _ ≤ L^σ*((2*L^(1/2:ℝ)*(1+L))*b) :=
        mul_le_mul_of_nonneg_left (hW.trans hPG1) (by positivity)
      _ = _ := by ring
  have hPart : (∑ p∈Top,1/(p:ℝ))=(∑ p∈TopBad,1/(p:ℝ))+(∑ p∈TopGood,1/(p:ℝ)) := by
    have hu : TopBad∪TopGood=Top := by ext p; simp only [TopBad,TopGood,Finset.mem_union,Finset.mem_filter]; tauto
    have hd : Disjoint TopBad TopGood := Finset.disjoint_left.mpr (by
      intro p h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
    rw [←hu,Finset.sum_union hd]
  have hPow := pratt_source_power_tail_numeric σ Y L T C D (by omega) hL hT hD hParam3 hY
  have hAll := cutoffCarmichael_actual_integer_count Y J M (by omega)
  change ((cutoffCarmichaelIntegerBad Y J M).card:ℝ)≤_
  change _≤(M:ℝ)*(b+(∑ p∈cutoffCarmichaelDeepTop Y J M,1/(p:ℝ))+(∑ p∈Top,1/(p:ℝ))) at hAll
  refine hAll.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hPart]
  have H : b+L^σ*(2*L^(1/2:ℝ)*(1+L))*b ≤ 15/L^D := by
    calc
      _ = (1+L^σ*(2*L^(1/2:ℝ)*(1+L)))*b := by ring
      _ ≤ _ := hPow
  change _≤203/L^D
  have HD : (∑ p∈cutoffCarmichaelDeepTop Y J M,1/(p:ℝ))≤94/L^D := hDeep
  linarith only [H,HD,hTop1,hTop2,show 203/L^D=15/L^D+94/L^D+94/L^D by ring]

#print axioms pratt_exact_carmichael_budget
end
end Pratt
