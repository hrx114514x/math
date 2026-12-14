import Suite.FKSGroupGainTightRep
import Mathlib.Logic.Relation

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section

/-- A finite balanced digraph in which any two vertices have a common
out-neighbor is strongly connected. The finite cut proof explicitly
rules out a nonzero arc entering a successor-closed reachable set. -/
theorem strongly_connected_of_balanced_common_successor {E : Type} [DecidableEq E] [Fintype E]
    (w : E→E→ℕ) (k : ℕ) (hOut : ∀ a, (∑ b,w a b)=k)
    (hIn : ∀ b, (∑ a,w a b)=k)
    (hMeet : ∀ a b,∃ c,0<w a c ∧ 0<w b c) :
    ∀ a b,Relation.ReflTransGen (fun a b=>0<w a b) a b := by
  classical
  intro a b
  let r (p q : E) := 0<w p q
  let U := (Finset.univ : Finset E).filter (Relation.ReflTransGen r a)
  have ha : a∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
  have hArc (u : E) (hu : u∈U) (v : E) (hv : v∉U) : w u v=0 := by
    by_contra! Hz
    exact hv (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 (Nat.pos_of_ne_zero Hz)⟩)
  have hOutU (u : E) (hu : u∈U) : (∑ v∈U,w u v)=k := by
    rw [← hOut u]
    exact Finset.sum_subset (Finset.subset_univ U) (fun v _ hv=>hArc u hu v hv)
  have hInU (v : E) : (∑ u∈U,w u v)≤k := by
    rw [← hIn v]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _=>Nat.zero_le _)
  have hFair : (∑ v∈U,∑ u∈U,w u v) = ∑ _v∈U,k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl hOutU
  have hNoEnter (u : E) (hu : u∉U) (v : E) (hv : v∈U) : w u v=0 := by
    by_contra! Hz
    have hD : w u v+(∑ z∈U,w z v)≤k := by
      have HE : (∑ z∈insert u U,w z v)=w u v+(∑ z∈U,w z v) := by rw [Finset.sum_insert hu]
      rw [← HE,← hIn v]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
    have hStrict : (∑ z∈U,w z v)<k := by omega
    have H := Finset.sum_lt_sum (s:=U) (fun z _=>hInU z) ⟨v,hv,hStrict⟩
    exact (not_lt_of_ge hFair.ge) H
  by_cases hbU : b∈U
  · exact (Finset.mem_filter.mp hbU).2
  exfalso
  obtain ⟨c,hac,hbc⟩ := hMeet a b
  have hc : c∈U := by
    by_contra h
    exact (Nat.ne_of_gt hac) (hArc a ha c h)
  exact (Nat.ne_of_gt hbc) (hNoEnter b hbU c hc)

#print axioms strongly_connected_of_balanced_common_successor
end
end FKS
