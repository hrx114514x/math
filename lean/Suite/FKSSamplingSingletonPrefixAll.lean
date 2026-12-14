import Suite.FKSSamplingSingletonPrefix

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingRestoreSingletons (ed : E→Finset V) (q : E→ℚ) :
    List E → List (SamplingAtom E) → List (SamplingAtom E)
  | [],L => L
  | e::R,L => samplingRestoreSingletons ed q R (samplingRestoreSingleton ed e q L)

theorem sampling_restore_singletons_correct (ed : E→Finset V) (q : E→ℚ)
    (hq : Feasible ed (fun f=>(q f:ℝ))) (R : List E) (hR : R.Nodup)
    (hSingleton : ∀ e∈R,(ed e).card=1)
    (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L)
    (hBelow : ∀ e,listSampleMarginal e L≤q e)
    (hZero : ∀ e∈R,listSampleMarginal e L=0) :
    let S := samplingRestoreSingletons ed q R L
    SamplingListProbability ed S ∧ S.length≤L.length+R.length ∧
      (∀ e,listSampleMarginal e S=if e∈R then q e else listSampleMarginal e L) ∧
      ∀ D,(∀ e∈R,denominatorGrid D (q e))→(∀ a∈L,denominatorGrid D a.1)→
        ∀ a∈S,denominatorGrid D a.1 := by
  induction R generalizing L with
  | nil => exact ⟨hL,by simp [samplingRestoreSingletons],by simp [samplingRestoreSingletons],fun _ _ h=>h⟩
  | cons e R ih =>
    obtain ⟨he,hR'⟩ := List.nodup_cons.mp hR
    let T := samplingRestoreSingleton ed e q L
    obtain ⟨hT,hLen,hMarg,hGrid⟩ := sampling_restore_singleton_correct ed e q hq (hSingleton e
      List.mem_cons_self) L hL hBelow (hZero e List.mem_cons_self)
    have hTB (f : E) : listSampleMarginal f T≤q f := by
      rw [hMarg]
      split <;> simp_all
    have hTZ (f : E) (hf : f∈R) : listSampleMarginal f T=0 := by
      have hNe : f≠e := fun H=>he (H ▸ hf)
      rw [hMarg,if_neg hNe]
      exact hZero f (List.mem_cons_of_mem _ hf)
    obtain ⟨hS,hSL,hSM,hSG⟩ := ih hR' (fun f hf=>hSingleton f (List.mem_cons_of_mem _ hf))
      T hT hTB hTZ
    refine ⟨hS,?_,?_,?_⟩
    · have HS : (samplingRestoreSingletons ed q (e::R) L).length≤T.length+R.length := hSL
      change T.length≤L.length+1 at hLen
      simp only [List.length_cons]
      omega
    · intro f
      change listSampleMarginal f (samplingRestoreSingletons ed q R T)=_
      rw [hSM,hMarg]
      by_cases h : f∈R <;> by_cases he : f=e <;> simp [h,he]
    · intro D hy hDL
      exact hSG D (fun f hf=>hy f (List.mem_cons_of_mem _ hf))
        (hGrid D (hy e List.mem_cons_self) hDL)

#print axioms sampling_restore_singletons_correct
end FKS
