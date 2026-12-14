import Suite.MatroidV22PrivateActualContraction
import Suite.MatroidV22PrivateForcedMatched
import Suite.MatroidV10PrivateSimplification

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C]
  [DecidableEq E] [DecidableEq V] [DecidableEq C]

/-- Contracting a prescribed original label forces its parallel classes
to zero even if the prescribed label is not one of the chosen representatives. -/
theorem private_original_parallel_forced_zero
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (rep : C → V → E) (color : V → C) (J : Finset E)
    (z : V → ℝ) (hz : ∀ v,0≤z v)
    (hFeas : ∀ c S,(∀ v∈S,color v=c) → rankLoad z S≤finiteContractRank (r c) J (S.image (rep c)))
    (e : E) (he : e∈J) (v : V)
    (hPar : r (color v) {e,rep (color v) v}≤1) : z v=0 := by
  classical
  let c := color v
  let a := rep c v
  have hR := parallel_insert_rank_eq (r c) (hr.mono c) (hr.submod c)
    e a (hr.singleton c e) (hr.singleton c a) hPar J
  rw [Finset.insert_eq_of_mem he] at hR
  have hh := hFeas c {v} (fun w hw => by rw [Finset.mem_singleton.mp hw])
  have hZero : finiteContractRank (r c) J {a}=0 := by
    unfold finiteContractRank
    rw [show ({a}:Finset E)∪J=insert a J by ext w; simp]
    omega
  have hLe : z v≤0 := by simpa [rankLoad,a,hZero] using hh
  exact le_antisymm hLe (hz v)

#print axioms private_original_parallel_forced_zero
end
end MatroidBounds
