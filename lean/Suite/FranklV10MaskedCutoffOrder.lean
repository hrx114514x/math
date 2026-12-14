import Suite.FranklV10MaskedPrioritySort
import Suite.FranklV10MaskedPriorityPrefix

namespace FranklV10MaskedCutoffOrder
open Finset FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedInfoLocal
open FranklV10MaskedWorld FranklV10MaskedOrderedBenchmark FranklV10MaskedPrioritySort FranklV10MaskedPriorityPrefix
open FranklV10MaskedSubsetDeficit FranklV10MaskedRegularForecast
noncomputable section

def cutoffMask {n : ℕ} (t : Fin n→ℝ) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => t i≤r)

theorem initial_cutoff {n : ℕ} (t : Fin n→ℝ) (r : ℝ) (e : Fin n≃Fin n) (he : OrderOK t e) :
    ∃ m≤n, (initialSites m n).image e=cutoffMask t r := by
  classical
  let S := cutoffMask (t ∘ e) r
  have hs (i j : Fin n) (hij : i≤j) (hj : j∈S) : i∈S := by
    have hh : t (e j)≤r := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,(he i j hij).trans hh⟩
  have hmap : S.image e=cutoffMask t r := by
    ext j
    simp only [S,cutoffMask,mem_image,mem_filter,mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,hi,he⟩
      rwa [he] at hi
    · intro hj
      exact ⟨e.symm j,by simpa using hj,e.apply_symm_apply j⟩
  have hprefix : ∃ m≤n,initialSites m n=S := by
    by_cases hfull : S=Finset.univ
    · refine ⟨n,le_rfl,?_⟩
      rw [hfull]
      ext i
      simp [initialSites,i.isLt]
    · let A := Finset.univ\S
      have hA : A.Nonempty := by
        by_contra h
        have hz : A=∅ := not_nonempty_iff_eq_empty.mp h
        exact hfull (eq_univ_of_forall (fun i => by
          by_contra hi
          have : i∈A := mem_sdiff.mpr ⟨mem_univ _,hi⟩
          rw [hz] at this
          simpa using this))
      let j := A.min' hA
      have hj : j∉S := (mem_sdiff.mp (A.min'_mem hA)).2
      refine ⟨j,j.isLt.le,?_⟩
      ext i
      change i∈Finset.univ.filter (fun i : Fin n => (i:ℕ)<(j:ℕ)) ↔ i∈S
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro hij
        by_contra hi
        have hmem : i∈A := mem_sdiff.mpr ⟨mem_univ _,hi⟩
        exact (not_le.mpr hij) (A.min'_le i hmem)
      · intro hi
        by_contra hij
        exact hj (hs j i (le_of_not_gt hij) hi)
  obtain ⟨m,hm,h⟩ := hprefix
  exact ⟨m,hm,by rw [h,hmap]⟩

/-- At every realized sorted priority vector, the selected-priority
subset is a prefix, and its deficit is exactly the sum of its input
forecast gaps. This is the deterministic chain part of (6). -/
theorem cutoff_deficit_chain {V : Type*} (Y : Words V) {n : ℕ} (t : Fin n→ℝ) (r : ℝ) :
    ∃ m≤n,(initialSites m n).image (priorityOrder t)=cutoffMask t r ∧
    subsetTotalCorrelation Y.support Y.mass (fun (v : V) (i : Fin n) => Y.bit v i) (cutoffMask t r) =
      ∑ k∈range m,
        (bitEntropy (siteRate (permWords Y (priorityOrder t)).support (permWords Y (priorityOrder t)).mass
          (permWords Y (priorityOrder t)).bit k) -
          ∑ a : History k,baseMass (permWords Y (priorityOrder t)) k a*
            bitEntropy (forecast (permWords Y (priorityOrder t)) k a)) := by
  obtain ⟨m,hm,he⟩ := initial_cutoff t r (priorityOrder t) (priorityOrder_sorted t)
  use m,hm,he
  rw [←he,←subsetCorrelation_perm Y (priorityOrder t)]
  exact deterministic_prefix_deficit (permWords Y (priorityOrder t)) hm

end
end FranklV10MaskedCutoffOrder
#print axioms FranklV10MaskedCutoffOrder.cutoff_deficit_chain
