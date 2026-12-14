import Suite.FKSSamplingSingletonCharge
import Suite.FKSSamplingSingletonPrefixAll
namespace FKS
open LeanSuite.SamplingThinning
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]
def samplingRestoreSingletonsCharged (ed : E→Finset V) (q : E→ℚ) :
    List E → List (SamplingAtom E) → List (SamplingAtom E) × ℕ
  | [],L => (L,0)
  | e::R,L =>
    let T := samplingRestoreSingletonCharged ed e q L
    let U := samplingRestoreSingletonsCharged ed q R T.value
    (U.1,T.ratOps+U.2)
theorem sampling_restore_singletons_charged_result (ed : E→Finset V) (q : E→ℚ)
    (R : List E) (L : List (SamplingAtom E)) :
    (samplingRestoreSingletonsCharged ed q R L).1=samplingRestoreSingletons ed q R L := by
  induction R generalizing L with
  | nil => rfl
  | cons e R ih =>
    simp only [samplingRestoreSingletonsCharged,samplingRestoreSingletons,ih,
      sampling_restore_singleton_charged_result]
theorem sampling_restore_singletons_charged_budget (ed : E→Finset V) (q : E→ℚ)
    (R : List E) (L : List (SamplingAtom E)) (S : ℕ) (hS : L.length+R.length≤S)
    (hq : Feasible ed (fun f=>(q f:ℝ))) (hR : R.Nodup)
    (hSingleton : ∀ e∈R,(ed e).card=1) (hL : SamplingListProbability ed L)
    (hBelow : ∀ e,listSampleMarginal e L≤q e)
    (hZero : ∀ e∈R,listSampleMarginal e L=0) :
    (samplingRestoreSingletonsCharged ed q R L).2≤R.length*(2*S+1) := by
  induction R generalizing L with
  | nil => simp [samplingRestoreSingletonsCharged]
  | cons e R ih =>
    let T := samplingRestoreSingletonCharged ed e q L
    obtain ⟨he,hR'⟩ := List.nodup_cons.mp hR
    have hEq : T.value=samplingRestoreSingleton ed e q L := sampling_restore_singleton_charged_result _ _ _ _
    obtain ⟨hT,hLen,hMarg,_⟩ := sampling_restore_singleton_correct ed e q hq
      (hSingleton e List.mem_cons_self) L hL hBelow (hZero e List.mem_cons_self)
    have hTL : SamplingListProbability ed T.value := hEq ▸ hT
    have hTLn : T.value.length≤L.length+1 := hEq ▸ hLen
    have hTB (f : E) : listSampleMarginal f T.value≤q f := by
      rw [hEq,hMarg]
      split <;> simp_all
    have hTZ (f : E) (hf : f∈R) : listSampleMarginal f T.value=0 := by
      have hNe : f≠e := fun H=>he (H ▸ hf)
      rw [hEq,hMarg,if_neg hNe]
      exact hZero f (List.mem_cons_of_mem _ hf)
    have hRec := ih T.value (by simp only [List.length_cons] at hS; omega) hR'
      (fun z hz=>hSingleton z (List.mem_cons_of_mem _ hz)) hTL hTB hTZ
    have hT : T.ratOps≤2*S+1 := by
      apply (sampling_restore_singleton_charged_budget ed e q L).trans
      gcongr
      omega
    change T.ratOps+(samplingRestoreSingletonsCharged ed q R T.value).2≤(R.length+1)*(2*S+1)
    rw [Nat.add_mul,one_mul,add_comm (R.length*(2*S+1))]
    exact Nat.add_le_add hT hRec
#print axioms sampling_restore_singletons_charged_budget
end FKS
