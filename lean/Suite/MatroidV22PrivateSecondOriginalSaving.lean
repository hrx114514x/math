import Suite.MatroidV22PrivateRecontraction
import Suite.MatroidV22PrivateSecondClipSaving
import Suite.MatroidV22PrivateForcedParallelZero

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Actual per-color saving when a second original label is contracted:
the chosen label need not be a fixed representative. -/
theorem private_second_original_label_saving
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (rep : C → V → E) (color : V → C) (J : Finset E) (e : E)
    (Own : Finset V) (slot : C → V) (hSlot : ∀ c,color (slot c)=c)
    (hPar : ∀ c,r c {e,rep c (slot c)}≤1)
    (x : V → ℝ) (hx : ∀ v,0≤x v)
    (hFeas : ∀ c S,(∀ v∈S,color v=c) →
      rankLoad x S≤finiteContractRank (r c) J (S.image (rep c))) :
    ∃ z : V → ℝ, (∀ v,0≤z v ∧ z v≤x v) ∧
      (∀ c S,(∀ v∈S,color v=c) →
        rankLoad z S≤finiteContractRank (r c) (J∪{e}) (S.image (rep c))) ∧
      (∑ v∈Finset.univ\Own,(x v-z v))≤ (∑ c : C,if slot c∈Own then (1-x (slot c)) else 1) := by
  classical
  obtain ⟨z,hz,hR,hPer,_⟩ :=
    private_actual_original_recontraction r hr rep color J {e} x hx hFeas
  refine ⟨z,hz,hR,private_second_clip_save_own_slot color Own slot hSlot x z
    (fun v => (hz v).2) (fun c => by simpa using hPer c) ?_⟩
  intro c _
  exact private_original_parallel_forced_zero r hr rep color (J∪{e}) z (fun v => (hz v).1)
    hR e (Finset.mem_union_right _ (Finset.mem_singleton_self e)) (slot c) (by rw [hSlot]; exact hPar c)

#print axioms private_second_original_label_saving
end
end MatroidBounds
