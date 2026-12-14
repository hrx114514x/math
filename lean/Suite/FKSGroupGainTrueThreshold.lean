import Suite.FKSGroupGainComponentLinksExact
import Suite.FKSGroupGainPerturbedMargin

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainThresholdNontrivialNu (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (p : Finset E→ℝ) : ℝ :=
  independentMean p (fun s t=>∑ C∈actualNontrivialComponents ed h τ s t,twowayHighNu ed h τ s t C)

theorem gain_threshold_nontrivial_nu_dominates
    (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ) (hp : ∀ s,0 ≤ p s) :
    thresholdNontrivialLinks ed h τ p/2 ≤ gainThresholdNontrivialNu ed h τ p := by
  have H (s t : Finset E) :
      nontrivialLinkCount ed (priceHigh h τ s) (priceHigh h τ t)/2 ≤ 
        ∑ C∈actualNontrivialComponents ed h τ s t,twowayHighNu ed h τ s t C := by
    unfold nontrivialLinkCount
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro C hC
    exact (component_nontrivial_count_comparison ed _ _ C (Finset.mem_filter.mp hC).2).2
  unfold thresholdNontrivialLinks gainThresholdNontrivialNu independentMean
  simp only [Finset.sum_div]
  exact Finset.sum_le_sum fun s _=>Finset.sum_le_sum fun t _=>by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (H s t) (mul_nonneg (hp s) (hp t))

theorem gain_threshold_nontrivial_links_nonneg
    (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ) (hp : ∀ s,0 ≤ p s) :
    0 ≤ thresholdNontrivialLinks ed h τ p := by
  unfold thresholdNontrivialLinks independentMean nontrivialLinkCount
  exact Finset.sum_nonneg fun s _=>Finset.sum_nonneg fun t _=>
    mul_nonneg (mul_nonneg (hp s) (hp t)) (Finset.sum_nonneg fun C _=>Nat.cast_nonneg _)

theorem gain_threshold_nontrivial_nu_nonneg
    (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ) (hp : ∀ s,0 ≤ p s) :
    0 ≤ gainThresholdNontrivialNu ed h τ p :=
  (div_nonneg (gain_threshold_nontrivial_links_nonneg ed h τ p hp) (by norm_num)).trans
    (gain_threshold_nontrivial_nu_dominates ed h τ p hp)

/-- Reduced threshold comparison on the true finite sampled graph.
The exceptional and boundary control are actual expectations; the
two marking bounds and numerical local upper margin must still
be proved for the chosen cost and classifications. -/
theorem gain_true_threshold_comparison
    (ed : E→Finset V) (h y : E→ℝ) (p : Finset E→ℝ)
    (τ ρ : ℝ) (bad : Finset (Finset E)) (n : ℕ)
    (off : ∀ s t : Finset E,highComponentVertex h τ s t→ℝ)
    (hτ : 0<τ) (hρ : 0 ≤ ρ) (hn : 1 ≤ n) (hsz : Fintype.card E ≤ n)
    (hp : Law ed p) (hh : ∀ e,0 ≤ h e) (hne : ∀ e,(ed e).Nonempty)
    (hy : ∀ e∈priceHigh h τ Finset.univ,0 ≤ y e)
    (hTarget : ∀ e∈priceHigh h τ Finset.univ,
      marginal p e ≤ (1+(1/10^28)/((ed e).card:ℝ)^3)*y e)
    (hNear : ∀ s,0<p s→s∉bad→GainLocalInsertBound ed h
      (priceHigh h τ Finset.univ) s ((1/10^18)*τ))
    (hGap : gainResidualCliqueGap ed (priceHigh h τ Finset.univ) y (1/10^6))
    (hBad : (∑ s∈bad,p s) ≤ ρ)
    (P P₀ B A₆ J L D₀ D₁ O cost : ℝ)
    (hLdef : L=gainThresholdNontrivialNu ed h τ p)
    (hD₀def : D₀=independentMean p (fun s t=>
      ((actualDirtyComponents ed h τ (1/10^18) (fun m=>m∈bad) s t).card:ℝ)))
    (hD₁bound : D₁ ≤ independentMean p (fun s t=>∑ C∈actualNontrivialComponents ed h τ s t,
           boundaryComponentMean ed h τ (1/10^18) s t (off s t) C))
    (hP : 0 ≤ P+P₀) (hJ : 0 ≤ J) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hB : B/50 ≤ 3*(P+P₀)+2*J+2*D₀+6*D₁)
    (hA₆ : A₆/4 ≤ 3*(P+P₀)+4*B+2*D₀+6*D₁)
    (hL : L ≤ P+P₀+2*B+4*A₆+12*D₁)
    (hO : O ≤ 100*(n:ℝ)^2*ρ)
    (hUpper : (P+P₀)/20000+J/16-2*D₀-2*D₁-O-2*(26+2/3)*10^18*highLowLoss ed h τ p
       ≤ 2*gainHighEnergy ed (priceHigh h τ Finset.univ) (marginal p)-cost)
    (hLower : 2*gainHighEnergy ed (priceHigh h τ Finset.univ) (marginal p)-
      120*gainClipD ed (priceHigh h τ Finset.univ) (marginal p) (fun e=>min (y e) (marginal p e)) ≤ cost) :
    thresholdNontrivialLinks ed h τ p ≤ 10^32*(highLowLoss ed h τ p+(n:ℝ)^2*ρ) := by
  classical
  let M := thresholdNontrivialLinks ed h τ p
  let A := highLowLoss ed h τ p
  let Energy := gainHighEnergy ed (priceHigh h τ Finset.univ) (marginal p)
  let D := gainClipD ed (priceHigh h τ Finset.univ) (marginal p) (fun e=>min (y e) (marginal p e))
  have Hlow : 0 ≤ A := by
    unfold A highLowLoss independentMean
    exact Finset.sum_nonneg fun s _=>Finset.sum_nonneg fun t _=>
      mul_nonneg (mul_nonneg (hp.1 s) (hp.1 t)) (Finset.sum_nonneg
        fun e _=>div_nonneg (Finset.sum_nonneg fun f _=>hh f) hτ.le)
  have Hcard (s : Finset E) (_ : 0<p s) : s.card ≤ n :=
    (Finset.card_le_univ s).trans hsz
  have Hbad' : (∑ s,if s∈bad then p s else 0) ≤ ρ := by
    simpa only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] using hBad
  have HD := dirty_components_mean ed h τ (1/10^18) ρ (fun m=>m∈bad) p hp n Hcard hh
    hτ (by norm_num) Hbad'
  have HBoundary := hD₁bound.trans (actual_boundary_components_mean ed h τ (1/10^18) p hp.1 off hτ (by norm_num))
  rw [← hD₀def] at HD
  change D₁ ≤ 7000*(1/10^18)*gainThresholdNontrivialNu ed h τ p at HBoundary
  rw [← hLdef] at HBoundary
  have Hn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have HL0 : 0 ≤ L := hLdef.symm ▸ gain_threshold_nontrivial_nu_nonneg ed h τ p hp.1
  have HLM : M/2 ≤ L := hLdef.symm ▸ gain_threshold_nontrivial_nu_dominates ed h τ p hp.1
  have hDC : D₀ ≤ 2*10^18*A+4*(n:ℝ)*ρ := by
    change D₀ ≤ 2*A/(1/10^18)+4*(n:ℝ)*ρ at HD
    exact HD.trans_eq (by ring)
  have Hbc : D₁ ≤ (7000/10^18)*L := HBoundary.trans_eq (by ring)
  have Hcmp := gain_perturbed_margin_closes M A L P P₀ B A₆ J D₀ D₁ n ρ O cost Energy D
    Hlow hP hJ hD₀ hD₁ HL0 Hn hρ hB hA₆ hL HLM hDC Hbc hO hUpper hLower
  have HG := gain_actual_threshold_absorb ed h y p τ ρ bad n hτ hρ hn hsz hp hh hne hy
    hTarget hNear hGap hBad
  rw [gain_expected_nonisolated_links_is_threshold] at HG
  exact HG Hcmp

#print axioms gain_true_threshold_comparison
end
end FKS
