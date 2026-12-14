import Suite.FranklV10MaskedOrderedThreshold
import Suite.FranklV10MaskedPriorityIntegral
import Suite.FranklV10MaskedRealBenchmarkCost

namespace FranklV10MaskedPriorityTheorem
open Finset Set MeasureTheory FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedInfoLocal
open FranklV10MaskedWorld FranklV10MaskedOrderedBenchmark FranklV10MaskedOrderedThreshold
open FranklV10MaskedFixedThresholdBound FranklV10MaskedSubsetDeficit FranklV10MaskedThresholdProcess
open FranklV10MaskedPriorityIntegral FranklV10MaskedRealBenchmark FranklV10MaskedRealBenchmarkCost
noncomputable section
variable {U V K : Type*} [MeasurableSpace K]

def priorityG (X : Words U) (Y : Words V) {n : ℕ} (ord : (Fin n→K)→Fin n≃Fin n) (u : Fin n→K) :=
  base (permWords X (ord u)) (permWords Y (ord u)) n
def priorityA (X : Words U) (Y : Words V) {n : ℕ} (ord : (Fin n→K)→Fin n≃Fin n)
    (a b : ℝ) (u : Fin n→K) :=
  softLoss (permWords X (ord u)) (permWords Y (ord u)) n a b
def priorityB (X : Words U) (Y : Words V) {n : ℕ} (ord : (Fin n→K)→Fin n≃Fin n)
    (b : ℝ) (u : Fin n→K) :=
  tail (permWords X (ord u)) (permWords Y (ord u)) n b
def priorityC (X : Words U) (Y : Words V) {n : ℕ} (ord : (Fin n→K)→Fin n≃Fin n)
    (b₀ : K→ℝ) (u : Fin n→K) :=
  comparisonCost (permWords X (ord u)) (permWords Y (ord u))
    (thresholdSchedule (ord u) (fun i => b₀ (u i))) n

theorem benchmarkDeficit_integrable (μ : Measure K) [IsProbabilityMeasure μ] (Y : Words V)
    (n : ℕ) (b₀ : K→ℝ) (hM : Measurable b₀) (hb₀ : ∀ k,0≤b₀ k) (hb₁ : ∀ k,b₀ k≤1) :
    Integrable (fun u : Fin n→K => benchmarkDeficit Y (fun i => b₀ (u i)))
      (Measure.pi fun _ => μ) := by
  let μP := Measure.pi (fun _ : Fin n => μ)
  let D := fun v : Fin n→Bool => subsetTotalCorrelation Y.support Y.mass (fun (w : V) (i : Fin n) => Y.bit w i)
    (univ.filter (fun i => v i=true))
  have hp (v : Fin n→Bool) : Integrable (probReal b₀ v) μP :=
    (integrable_const (1:ℝ)).mono' (probReal_measurable b₀ hM v).aestronglyMeasurable
      (ae_of_all μP (fun u => by simpa only [Real.norm_eq_abs,abs_of_nonneg (probReal_unit b₀ hb₀ hb₁ v u).1]
        using (probReal_unit b₀ hb₀ hb₁ v u).2))
  change Integrable (fun u => ∑ v,probReal b₀ v u*D v) μP
  exact integrable_finset_sum _ (fun v _ => (hp v).mul_const (D v))

/-- Theorem 2's full real priority average and exact benchmark
D(β), with the sharper site-information costs of (9). The order
selector can be arbitrary, provided its displayed statistics
are integrable (automatic for a measurable finite order selector
and a bounded measurable threshold profile). -/
theorem integrated_ordered_mask_bound (μ : Measure K) [IsProbabilityMeasure μ]
    (X : Words U) (Y : Words V) (n : ℕ)
    (ord : (Fin n→K)→Fin n≃Fin n) (b₀ : K→ℝ) {s t a b : ℝ}
    (hM : Measurable b₀) (hb₀ : ∀ k,0≤b₀ k) (hb₁ : ∀ k,b₀ k≤1)
    (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hs : ∀ i : Fin n,siteRate X.support X.mass X.bit i=s)
    (ht : ∀ i : Fin n,siteRate Y.support Y.mass Y.bit i=t)
    (hG : Integrable (priorityG X Y ord) (Measure.pi fun _ => μ))
    (hA : Integrable (priorityA X Y ord a b) (Measure.pi fun _ => μ))
    (hB : Integrable (priorityB X Y ord b) (Measure.pi fun _ => μ))
    (hC : Integrable (priorityC X Y ord b₀) (Measure.pi fun _ => μ)) :
    let μP := Measure.pi (fun _ : Fin n => μ)
    let β := ∫ k,b₀ k ∂μ
    (∫ u,priorityG X Y ord u ∂μP)+maskC a b*max
      (s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n)-
        benchmarkDeficit Y (fun _ : Fin n => β)-
        (∫ u,priorityA X Y ord a b u ∂μP)-
        (∫ u,priorityB X Y ord b u ∂μP)-
        (∫ u,priorityC X Y ord b₀ u ∂μP)) 0≤outEntropy X Y n := by
  dsimp only
  let μP := Measure.pi (fun _ : Fin n => μ)
  let L := s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n)
  let D := fun u : Fin n→K => benchmarkDeficit Y (fun i => b₀ (u i))
  let G := priorityG X Y ord
  let A := priorityA X Y ord a b
  let B := priorityB X Y ord b
  let C := priorityC X Y ord b₀
  let Δ := fun u => L-D u-C u
  have hD : Integrable D μP := benchmarkDeficit_integrable μ Y n b₀ hM hb₀ hb₁
  have hΔ : Integrable Δ μP := ((integrable_const L).sub hD).sub hC
  have hmax : Integrable (fun u => max (Δ u-A u-B u) 0) μP :=
    ((hΔ.sub hA).sub hB).sup (integrable_const 0)
  have hl (u : Fin n→K) : G u+maskC a b*max (Δ u-A u-B u) 0≤outEntropy X Y n := by
    have hh := ordered_threshold_bound X Y (ord u) (fun i => b₀ (u i)) (fun i => ⟨hb₀ _,hb₁ _⟩)
      ha ha' hb hb' hs ht
    dsimp only at hh
    change G u+maskC a b*max (L-D u-A u-B u-C u) 0≤_ at hh
    have he : Δ u-A u-B u=L-D u-A u-B u-C u := by unfold Δ; ring
    rwa [he]
  have hh := positive_part_after_priority_integral μP G Δ A B (maskC_nonneg ha ha' hb.le hb')
    hG hΔ hA hB hmax (ae_of_all μP hl)
  have he : (∫ u,Δ u ∂μP)=L-(∫ u,D u ∂μP)-(∫ u,C u ∂μP) := by
    have h₁ : (∫ u,Δ u ∂μP)=(∫ u,L-D u ∂μP)-(∫ u,C u ∂μP) :=
      integral_sub ((integrable_const L).sub hD) hC
    have h₂ : (∫ u,L-D u ∂μP)=(∫ _ : Fin n→K,L ∂μP)-(∫ u,D u ∂μP) :=
      integral_sub (integrable_const L) hD
    rw [h₁,h₂]
    simp
  have hd : (∫ u,D u ∂μP)=benchmarkDeficit Y (fun _ : Fin n => ∫ k,b₀ k ∂μ) :=
    real_integrated_benchmark_cost μ b₀ hM hb₀ hb₁ _
  rw [he,hd] at hh
  have hEq : L-benchmarkDeficit Y (fun _ : Fin n => ∫ k,b₀ k ∂μ)-(∫ u,C u ∂μP)-
      (∫ u,A u ∂μP)-(∫ u,B u ∂μP) =
      L-benchmarkDeficit Y (fun _ : Fin n => ∫ k,b₀ k ∂μ)-(∫ u,A u ∂μP)-
        (∫ u,B u ∂μP)-(∫ u,C u ∂μP) := by ring
  rw [hEq] at hh
  exact hh

end
end FranklV10MaskedPriorityTheorem
#print axioms FranklV10MaskedPriorityTheorem.integrated_ordered_mask_bound
