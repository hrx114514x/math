import Suite.PrattResumeHeightMainTheorem
import Suite.PrattResumeCarmichaelExactBudget

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def prattCarmichaelFullExceptions (M : ℕ) (C : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 17 M).filter (fun n=>C*Real.log (Real.log (n:ℝ))*
    Real.log (Real.log (Real.log (n:ℝ)))<(groupCarmichaelDepth n:ℝ))

theorem pratt_carmichael_count_from_ambient_cutoff (M : ℕ) (C T : ℝ)
    (hM : 17≤M) (hC : 1≤C)
    (hT : T=Real.log (Real.log (M:ℝ))) (hT4 : 4≤T) (hTL : 1≤Real.log T) :
    ((prattCarmichaelFullExceptions M (4*(5*(C+1)+2))).card:ℝ)≤
      Real.sqrt (M:ℝ)+
        (cutoffCarmichaelIntegerBad (prattSourceCutoff C T) (prattSourceDepth C T) M).card := by
  classical
  let S := Finset.Icc 1 (Nat.sqrt M)
  let Y := prattSourceCutoff C T
  let J := prattSourceDepth C T
  let A := cutoffCarmichaelIntegerBad Y J M
  obtain ⟨hY4,_,hYlog⟩:=pratt_source_cutoff_bounds C T hC hT4 hTL
  have hJ : (J:ℝ)≤(C+1)*T+1 := by
    have H := (pratt_source_depth_bounds C T (by positivity)).2
    change (J:ℝ)≤C*T+1 at H
    nlinarith only [H,hT4]
  have Hscale := cutoffCarmichael_threshold_scale Y J T (C+1) (by omega) (by linarith) (by linarith) hTL hYlog hJ
  have hSub : prattCarmichaelFullExceptions M (4*(5*(C+1)+2)) ⊆ S∪A := by
    intro n hn
    obtain ⟨hI,hbad⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn17,hnM⟩:=Finset.mem_Icc.mp hI
    by_cases h : n≤Nat.sqrt M
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega,h⟩)
    · have hSQ : (M:ℝ)≤(n:ℝ)^2 := by
        exact_mod_cast ((Nat.sqrt_lt'.mp (by omega : Nat.sqrt M<n)).le)
      have HT := pratt_log_bounds_above_nat_sqrt M n (by simpa [hT] using hT4)
        (by omega) (by omega) (by omega)
      have hscale := pratt_iterated_log_scale_upper_range (M:ℝ) (n:ℝ)
        (by exact_mod_cast (by omega : 1<n)) (by exact_mod_cast hnM) hSQ HT.1 HT.2
      rw [←hT] at hscale
      have hK : 0≤5*(C+1)+2 := by linarith
      have hMul := mul_le_mul_of_nonneg_left hscale hK
      have hA : J+1+Nat.log 2 (Y^2)<groupCarmichaelDepth n := by
        by_contra! H
        have H' : (groupCarmichaelDepth n:ℝ)≤((J+1+Nat.log 2 (Y^2):ℕ):ℝ) := by exact_mod_cast H
        nlinarith only [H',Hscale,hMul,hbad]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hnM⟩,hA⟩)
  have H : (((prattCarmichaelFullExceptions M (4*(5*(C+1)+2))).card):ℝ)≤(S.card:ℝ)+(A.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have HS : (S.card:ℝ)≤Real.sqrt (M:ℝ) := by
    have HS₁ : S.card = Nat.sqrt M := by simp [S,Nat.card_Icc]
    rw [HS₁]
    exact pratt_nat_sqrt_cast_le M
  exact H.trans (add_le_add_right HS _)

theorem pratt_manuscript_carmichael_final (D : ℝ) (hD : 0<D) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ M : ℕ in atTop,
      ((prattCarmichaelFullExceptions M K).card:ℝ)≤(M:ℝ)*(204/(Real.log (M:ℝ))^D) := by
  classical
  obtain ⟨σ,t,δ,Q₀,_,ht,hδ,hQ,Hrows⟩ := pratt_manuscript_good_path_rows
  obtain ⟨C,hC,hParam1,hParam2⟩ := pratt_source_choose_cutoff_constant σ D (δ/2) t
    hD (by positivity) ht
  refine ⟨4*(5*(C+1)+2),by linarith,?_⟩
  have hN : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hT' := Real.tendsto_log_atTop.comp hL
  have hTL' := Real.tendsto_log_atTop.comp hT'
  have hS := hN.eventually (pratt_discard_sqrt_negligible D)
  filter_upwards [pratt_eventual_growth_inputs C hC Q₀,hS,
    hTL'.eventually (eventually_ge_atTop (D+(σ:ℝ)+3))] with M H Hsmall hCL
  dsimp only at H
  obtain ⟨hM,hL,hT,hTL,hGrow,hYC⟩:=H
  let T := Real.log (Real.log (M:ℝ))
  let Y := prattSourceCutoff C T
  let J := prattSourceDepth C T
  obtain ⟨E,hE,hRow⟩ := Hrows M
  let G := prattCanonicalGood M Q₀ E
  have hG (q : ℕ) (hq : G q) : q.Prime ∧ q≤M := ⟨hq.1,hq.2.1⟩
  have hY4 := (pratt_source_cutoff_bounds C T hC hT hTL).1
  have hc : cutoffCarmichaelDeepTop Y J M ⊆
      prattExceptionalTop M (prattRealExceptionalRoots Y M Q₀ E) G ∪ prattDeepGoodTop Y J M G := by
    refine pratt_literal_cutoff_top_cover Y M J G _ _ (by omega) hG ?_ ?_
    · intro q h1 h2 h3 h4
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2⟩,h3,h4⟩
    · intro p hp
      obtain ⟨hI,hp',hJ⟩:=Finset.mem_filter.mp hp
      obtain ⟨hpY,hpM⟩:=Finset.mem_Icc.mp hI
      exact ⟨hp',hpY,hpM,hJ⟩
  have hP3 : D+σ+3≤C*Real.log T := by
    refine hCL.trans ?_
    exact le_mul_of_one_le_left (by linarith : 0≤Real.log T) hC
  have hd := (pratt_exact_cutoff_budget σ M Q₀ t δ C D E ht hδ (by omega) hL hC hD
    T rfl hT hTL hGrow hYC hParam1 hParam2 hE (hRow prattCanonicalDyad) hc).2
  have hb := pratt_exact_carmichael_budget σ M Q₀ t δ C D E ht hδ (by omega) hL hC hD
    T rfl hT hTL hGrow hYC hParam1 hParam2 hP3 hE (hRow prattCanonicalDyad) hd
  have hz := pratt_carmichael_count_from_ambient_cutoff M C T hM hC rfl hT hTL
  calc
    _ ≤ Real.sqrt (M:ℝ)+(cutoffCarmichaelIntegerBad Y J M).card := hz
    _ ≤ (M:ℝ)/(Real.log (M:ℝ))^D+(M:ℝ)*(203/(Real.log (M:ℝ))^D) :=
      add_le_add Hsmall hb
    _ = _ := by ring

#print axioms pratt_manuscript_carmichael_final
end
end Pratt
