import Suite.FKSSamplingExecutableOracle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false

section
variable {E : Type} [LinearOrder E]

def samplingRatPrice (h : E→ℚ) (m : Finset E) : ℚ := ∑ e∈m,h e

def samplingBestRatPrice (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) : ℚ :=
  (S.image (samplingRatPrice h)).max' (hs.image _)

def samplingBestTieKeys (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) : Finset (List E) :=
  (S.filter (fun m=>samplingRatPrice h m=samplingBestRatPrice h S hs)).image (Finset.sort (·≤·))

theorem samplingBestTieKeys_nonempty (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) :
    (samplingBestTieKeys h S hs).Nonempty := by
  obtain ⟨m,hm,hp⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image (samplingRatPrice h)) (hs.image _))
  exact ⟨_,Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨hm,hp⟩,rfl⟩⟩

/-- Return the lexicographically first matching among the highest
rational scores. Both max and tie selection use actual finite data. -/
def samplingPickBest (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) : Finset E :=
  ((samplingBestTieKeys h S hs).min' (samplingBestTieKeys_nonempty h S hs)).toFinset

theorem sampling_pick_best_correct (h : E→ℚ) (S : Finset (Finset E)) (hs : S.Nonempty) :
    samplingPickBest h S hs∈S ∧
      ∀ m∈S,samplingRatPrice h m≤samplingRatPrice h (samplingPickBest h S hs) := by
  have HK := Finset.min'_mem (samplingBestTieKeys h S hs) (samplingBestTieKeys_nonempty h S hs)
  obtain ⟨m,hm,hKey⟩ := Finset.mem_image.mp HK
  have hEq : samplingPickBest h S hs=m := by
    unfold samplingPickBest
    rw [← hKey,Finset.sort_toFinset]
  obtain ⟨HM,hM⟩ := Finset.mem_filter.mp hm
  rw [hEq]
  refine ⟨HM,?_⟩
  intro p hp
  rw [hM]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)

theorem sampling_rat_price_cast (h : E→ℚ) (m : Finset E) :
    (samplingRatPrice h m:ℝ)=samplingPrice (fun e=>(h e:ℝ)) m := by
  unfold samplingRatPrice samplingPrice
  push_cast <;> rfl
end

#print axioms sampling_pick_best_correct
end FKS
