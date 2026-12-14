import Suite.FranklV10MaskedCutoffOrder
import Suite.FranklV10MaskedCutoffLaw

namespace FranklV10MaskedCutoffForecast
open Finset MeasureTheory FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedInfoLocal
open FranklV10MaskedWorld FranklV10MaskedOrderedBenchmark FranklV10MaskedOrderedThreshold
open FranklV10MaskedSubsetDeficit FranklV10MaskedRegularForecast FranklV10MaskedPrioritySort
open FranklV10MaskedCutoffOrder FranklV10MaskedCutoffLaw FranklV10MaskedPriorityPrefix
open FranklV10MaskedUniformThreshold
noncomputable section
variable {V : Type*}

def siteGap (Y : Words V) (k : ℕ) :=
  bitEntropy (siteRate Y.support Y.mass Y.bit k)-
    (∑ a : History k,baseMass Y k a*bitEntropy (forecast Y k a))

theorem cutoff_deficit_as_forecast_sum (Y : Words V) {n : ℕ} (u : Fin n→ℝ) (r : ℝ) :
    subsetTotalCorrelation Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i) (cutoffMask u r) =
      ∑ i : Fin n,if u (priorityOrder u i)≤r then siteGap (permWords Y (priorityOrder u)) i else 0 := by
  let e := priorityOrder u
  let F := siteGap (permWords Y e)
  obtain ⟨m,hm,he,hD⟩ := cutoff_deficit_chain Y u r
  have hmem (i : Fin n) : u (e i)≤r ↔ (i:ℕ)<m := by
    have hb : e i∈cutoffMask u r ↔ u (e i)≤r := by simp [cutoffMask]
    rw [← hb,← he]
    constructor
    · intro hi
      obtain ⟨j,hj,heq⟩ := mem_image.mp hi
      have hji : j=i := e.injective heq
      rw [hji] at hj
      exact (mem_filter.mp hj).2
    · intro h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  change _=∑ i : Fin n,if u (e i)≤r then F i else 0
  simp only [hmem]
  have ht := Fin.sum_univ_eq_sum_range (n := n) (fun k => if k<m then F k else 0)
  rw [ht,hD]
  change (∑ k∈range m,F k)=∑ k∈range n,if k<m then F k else 0
  have heq : (∑ k∈range m,if k<m then F k else 0)=∑ k∈range m,F k :=
    sum_congr rfl (fun k hk => if_pos (mem_range.mp hk))
  rw [← heq]
  exact sum_subset (range_subset.mpr hm) (fun k _ hk => if_neg (fun h => hk (mem_range.mpr h)))

/-- Equation (6) of the note: actual Bernoulli-subsampled deficit is
the expected sum of the exact forecast gaps of the sites with priority
at most r. Chronological and site indexing are related by the verified
reading permutation. -/
theorem cutoff_forecast_deficit (Y : Words V) (n : ℕ) {r : ℝ} (hr : 0≤r) (hr' : r≤1) :
    benchmarkDeficit Y (fun _ : Fin n => r) =
      ∫ u : Fin n→ℝ,(∑ i : Fin n,if u (priorityOrder u i)≤r then
        siteGap (permWords Y (priorityOrder u)) i else 0) ∂(Measure.pi fun _ => unitUniform) := by
  let D := subsetTotalCorrelation Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i)
  have he (u : Fin n→ℝ) : bitMask (cutoffBits u r)=cutoffMask u r := by
    ext i
    simp [bitMask,cutoffBits,cutoffMask]
  have h := cutoff_expected_cost hr hr' D
  change (∫ u,subsetTotalCorrelation Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i)
    (bitMask (cutoffBits u r)) ∂(Measure.pi fun _ => unitUniform))=_ at h
  simp_rw [he,cutoff_deficit_as_forecast_sum] at h
  exact h.symm

end
end FranklV10MaskedCutoffForecast
#print axioms FranklV10MaskedCutoffForecast.cutoff_forecast_deficit
