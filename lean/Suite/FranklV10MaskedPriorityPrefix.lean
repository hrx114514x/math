import Suite.FranklV10MaskedOrderedBenchmark
import Suite.FranklV10MaskedRegularForecast

namespace FranklV10MaskedPriorityPrefix
open Finset FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedJointChain FranklV10MaskedObsChain FranklV10MaskedSubsetDeficit FranklV10MaskedInfoLocal
open FranklV10MaskedWorld FranklV10MaskedOrderInvariance FranklV10MaskedOrderedBenchmark
open FranklV10MaskedRegularForecast
noncomputable section
variable {V : Type*}

def initialSites (m n : ℕ) : Finset (Fin n) := univ.filter (fun i => (i:ℕ)<m)

def initialSiteEquiv {m n : ℕ} (h : m≤n) : Fin m≃{i : Fin n // i∈initialSites m n} :=
  ⟨fun i => ⟨i.castLE h,by simp [initialSites,i.isLt]⟩,
   fun i => ⟨i.1,(mem_filter.mp i.2).2⟩,
   fun _ => rfl, fun _ => rfl⟩

/-- Exact per-order version of the entropy deficit chain (6), for an
arbitrary deterministic prefix. The forecast is the true pre-bit
forecast from the original word distribution. -/
theorem deterministic_prefix_deficit (Y : Words V) {m n : ℕ} (hmn : m≤n) :
    subsetTotalCorrelation Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i) (initialSites m n) =
      ∑ k∈range m,
        (bitEntropy (siteRate Y.support Y.mass Y.bit k)-
         (∑ a : History k,baseMass Y k a*bitEntropy (forecast Y k a))) := by
  let T := initialSites m n
  let e := initialSiteEquiv hmn
  let g := viewSubset T (fun (v : V) (i : Fin n) => Y.bit v i)
  let code : ({i : Fin n // i∈T}→Bool)≃(Fin m→Bool) :=
    ⟨fun v => v ∘ e,fun v => v ∘ e.symm,
      fun v => by funext i; simp,fun v => by funext i; simp⟩
  have hmap : code ∘ g=finiteWord Y.bit m := rfl
  have hent : obsEntropy Y.support Y.mass g=prefixEntropy Y.support Y.mass Y.bit m := by
    rw [prefix_entropy_finite_word,←hmap,observation_entropy_equiv]
  have hsum : (∑ i∈T,bitEntropy (siteRate Y.support Y.mass Y.bit i))=
      ∑ i : Fin m,bitEntropy (siteRate Y.support Y.mass Y.bit i) := by
    have hT : (Finset.univ : Finset (Fin m)).image (fun i => i.castLE hmn)=T := by
      ext i
      simp only [mem_image,mem_univ,true_and,T,initialSites,mem_filter]
      constructor
      · rintro ⟨j,rfl⟩
        exact j.isLt
      · intro hi
        exact ⟨⟨i,hi⟩,rfl⟩
    rw [← hT]
    exact sum_image (fun i _ j _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h))
  unfold subsetTotalCorrelation
  change (∑ i∈T,bitEntropy (siteRate Y.support Y.mass Y.bit i))-obsEntropy Y.support Y.mass g=_
  have hs := Fin.sum_univ_eq_sum_range (n := m) (fun k => bitEntropy (siteRate Y.support Y.mass Y.bit k))
  rw [hsum,hs,hent,fixed_forecasts_chain,sum_sub_distrib]

end
end FranklV10MaskedPriorityPrefix
#print axioms FranklV10MaskedPriorityPrefix.deterministic_prefix_deficit
