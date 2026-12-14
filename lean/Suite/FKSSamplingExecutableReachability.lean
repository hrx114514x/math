import Suite.FKSGroupGraph
import Mathlib.Logic.Relation

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

section
variable {A : Type*} [DecidableEq A] [Fintype A]

/-- A bounded, executable graph search over explicit finite vertices.
No quotient or classical reachability decision is evaluated. -/
def samplingGraphGrow (r : A→A→Prop) [DecidableRel r] (U : Finset A) : Finset A :=
  U ∪ (Finset.univ.filter (fun v=>∃ w∈U,r w v))

def samplingGraphReach (r : A→A→Prop) [DecidableRel r] (a : A) : ℕ→Finset A
  | 0 => {a}
  | n+1 => samplingGraphGrow r (samplingGraphReach r a n)

theorem sampling_graph_reach_mono (r : A→A→Prop) [DecidableRel r] (a : A) :
    Monotone (samplingGraphReach r a) :=
  monotone_nat_of_le_succ (fun n=>Finset.subset_union_left)

theorem sampling_graph_reach_stable (r : A→A→Prop) [DecidableRel r] (a : A) (n : ℕ)
    (h : samplingGraphReach r a (n+1)=samplingGraphReach r a n) :
    ∀ j, samplingGraphReach r a (n+j)=samplingGraphReach r a n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,samplingGraphReach,ih]
    exact h

theorem sampling_graph_reach_saturated (r : A→A→Prop) [DecidableRel r] (a : A) :
    samplingGraphReach r a (Fintype.card A+1)=samplingGraphReach r a (Fintype.card A) := by
  let N := Fintype.card A
  by_contra h
  have Hstrict (n : ℕ) (hn : n<N) :
      samplingGraphReach r a n ⊂ samplingGraphReach r a (n+1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sampling_graph_reach_mono r a (by omega),?_⟩
    intro hnEq
    have H := sampling_graph_reach_stable r a n hnEq.symm
    have hN : n+(N-n)=N := by omega
    have hN' : n+(N-n+1)=N+1 := by omega
    have H1 := H (N-n)
    have H2 := H (N-n+1)
    rw [hN] at H1
    rw [hN'] at H2
    exact h (H2.trans H1.symm)
  have hCard (n : ℕ) (hn : n≤N) : n+1≤(samplingGraphReach r a n).card := by
    induction n with
    | zero => simp [samplingGraphReach]
    | succ n ih =>
      have H := Finset.card_lt_card (Hstrict n (by omega))
      have := ih (by omega)
      omega
  have hU : (samplingGraphReach r a N).card≤N := Finset.card_le_univ _
  have H := hCard N le_rfl
  omega

theorem sampling_graph_reach_sound (r : A→A→Prop) [DecidableRel r] (a : A) :
    ∀ n v, v∈samplingGraphReach r a n → Relation.ReflTransGen r a v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have h : v=a := Finset.mem_singleton.mp hv
    exact h ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    intro v hv
    rw [samplingGraphReach,samplingGraphGrow,Finset.mem_union,Finset.mem_filter] at hv
    rcases hv with h|⟨_,w,hw,hr⟩
    · exact ih _ h
    · exact Relation.ReflTransGen.tail (ih _ hw) hr

theorem sampling_graph_reach_complete (r : A→A→Prop) [DecidableRel r] (a v : A) :
    v∈samplingGraphReach r a (Fintype.card A) ↔ Relation.ReflTransGen r a v := by
  refine ⟨sampling_graph_reach_sound r a _ _,?_⟩
  intro h
  induction h with
  | refl =>
    exact sampling_graph_reach_mono r a (Nat.zero_le _) (Finset.mem_singleton_self a)
  | tail _ hp ih =>
    rw [← sampling_graph_reach_saturated r a,samplingGraphReach,samplingGraphGrow]
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,ih,hp⟩))

theorem sampled_graph_eqvgen_iff (r : A→A→Prop) [DecidableRel r] (hr : Symmetric r) (a v : A) :
    Relation.EqvGen r a v ↔ v∈samplingGraphReach r a (Fintype.card A) := by
  rw [sampling_graph_reach_complete]
  constructor
  · intro h
    induction h with
    | rel _ _ H => exact Relation.ReflTransGen.single H
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact Relation.ReflTransGen.symmetric hr ih
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro H
    induction H with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hp ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hp)
end

#print axioms sampling_graph_reach_complete
#print axioms sampled_graph_eqvgen_iff
end FKS
