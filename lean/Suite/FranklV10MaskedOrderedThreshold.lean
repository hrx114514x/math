import Suite.FranklV10MaskedOrderedBenchmark

namespace FranklV10MaskedOrderedThreshold
open Finset Set FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedInfoLocal
open FranklV10MaskedOrderInvariance FranklV10MaskedOrderedBenchmark FranklV10MaskedWorld
open FranklV10MaskedSubsetDeficit FranklV10MaskedFixedThresholdBound FranklV10MaskedThresholdProcess
noncomputable section
variable {U V : Type*}

theorem permWords_rate {n : ℕ} (X : Words U) (e : Fin n≃Fin n) (i : Fin n) :
    siteRate (permWords X e).support (permWords X e).mass (permWords X e).bit i=
      siteRate X.support X.mass X.bit (e i) := by
  unfold siteRate permWords
  dsimp only
  simp only [permBits_fin]

theorem permWords_entropy {n : ℕ} (X : Words U) (e : Fin n≃Fin n) :
    prefixEntropy (permWords X e).support (permWords X e).mass (permWords X e).bit n =
      prefixEntropy X.support X.mass X.bit n :=
  permuted_reading_entropy X.support X.mass X.bit e

theorem permWords_outputEntropy {n : ℕ} (X : Words U) (Y : Words V) (e : Fin n≃Fin n) :
    outEntropy (permWords X e) (permWords Y e) n=outEntropy X Y n := by
  let C := fun (uv : U×V) k => X.bit uv.1 k && Y.bit uv.2 k
  unfold outEntropy
  change prefixEntropy (X.support×ˢY.support) (fun uv => X.mass uv.1*Y.mass uv.2)
    (fun uv k => permBits e X.bit uv.1 k && permBits e Y.bit uv.2 k) n=
      prefixEntropy (X.support×ˢY.support) (fun uv => X.mass uv.1*Y.mass uv.2) C n
  apply Eq.trans _ (permuted_reading_entropy (X.support×ˢY.support) (fun uv => X.mass uv.1*Y.mass uv.2) C e)
  apply FranklV10MaskedInfoConditional.prefix_entropy_congr
  intro uv k hk
  let j : Fin n := ⟨k,hk⟩
  change (permBits e X.bit uv.1 j && permBits e Y.bit uv.2 j)=permBits e C uv j
  simp only [permBits_fin]
  rfl

def benchmarkDeficit {n : ℕ} (Y : Words V) (b : Fin n→ℝ) :=
  ∑ v : Fin n→Bool,(∏ i : Fin n,bernoulliMass (b i) (v i))*
    subsetTotalCorrelation Y.support Y.mass (fun (w : V) (j : Fin n) => Y.bit w j)
      (univ.filter (fun i => v i=true))

/-- One exact ordered comparison, after pulling both input laws
and the benchmark back to the original site labels. -/
theorem ordered_threshold_bound {n : ℕ} (X : Words U) (Y : Words V)
    (e : Fin n≃Fin n) (b₀ : Fin n→ℝ) {s t a b : ℝ}
    (hb₀ : ∀ i,b₀ i∈Icc (0:ℝ) 1) (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1)
    (hs : ∀ i : Fin n,siteRate X.support X.mass X.bit i=s)
    (ht : ∀ i : Fin n,siteRate Y.support Y.mass Y.bit i=t) :
    let X' := permWords X e
    let Y' := permWords Y e
    let B₀ := thresholdSchedule e b₀
    base X' Y' n+maskC a b*max
      (s*((n:ℝ)*bitEntropy t-prefixEntropy Y.support Y.mass Y.bit n)-
        benchmarkDeficit Y b₀-softLoss X' Y' n a b-tail X' Y' n b-comparisonCost X' Y' B₀ n) 0
      ≤outEntropy X Y n := by
  have hb₀' (k : ℕ) : thresholdSchedule e b₀ k∈Icc (0:ℝ) 1 := by
    by_cases hk : k<n
    · unfold thresholdSchedule
      rw [dif_pos hk]
      exact hb₀ (e ⟨k,hk⟩)
    · unfold thresholdSchedule
      rw [dif_neg hk]
      exact ⟨le_rfl,zero_le_one⟩
  have hh := fixed_threshold_bound (permWords X e) (permWords Y e) n (thresholdSchedule e b₀) hb₀'
    ha ha' hb hb' (fun i => (permWords_rate X e i).trans (hs (e i)))
    (fun i => (permWords_rate Y e i).trans (ht (e i)))
  rw [permWords_outputEntropy,permWords_entropy,comparison_deficit_ordered] at hh
  exact hh

end
end FranklV10MaskedOrderedThreshold
#print axioms FranklV10MaskedOrderedThreshold.ordered_threshold_bound
