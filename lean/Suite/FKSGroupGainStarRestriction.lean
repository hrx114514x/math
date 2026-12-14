import Suite.FKSGroupGainGroupedReserved

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V}

/-- Geometry of a real retained star after temporarily discarding an
arbitrary subset of its two-edge clients. The original center and all
larger clients, including the center-avoiding part, are unchanged. -/
def ActualStarPartition.gain_restrict_two
    (S : ActualStarPartition ed) (drop : Finset E) (hbig : 4≤(S.two.subtype (fun e => e∉drop)).card) :
    ActualStarPartition (fun e : {e : E // e∉drop} => ed e.1) where
  center := S.center
  two := S.two.subtype (fun e => e∉drop)
  large := S.large.subtype (fun e => e∉drop)
  avoid := S.avoid.subtype (fun e => e∉drop)
  leaf := fun e => S.leaf e.1
  partition := by
    ext e
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    have H : e.1∈S.two∪S.large∪S.avoid := by rw [S.partition]; exact Finset.mem_univ _
    simpa only [Finset.mem_union,Finset.mem_subtype] using H
  two_form := fun e he => S.two_form e.1 (by simpa using he)
  high_center := fun e he => S.high_center e.1 (by simpa using he)
  high_avoid := fun e he => S.high_avoid e.1 (by simpa using he)
  leaf_inj := by
    intro e he f hf H
    exact Subtype.ext (S.leaf_inj (by simpa using he) (by simpa using hf) H)
  large_enough := hbig

theorem ActualStarPartition.gain_avoiding_mass_unchanged
    (S : ActualStarPartition ed) (drop : Finset E) (hd : drop⊆S.two)
    (w : E→ℝ) :
    (∑ e∈S.avoid.subtype (fun e => e∉drop),w e.1)=∑ e∈S.avoid,w e := by
  classical
  have HE : (S.avoid.subtype (fun e => e∉drop)).image Subtype.val=S.avoid := by
    ext e
    constructor
    · intro he
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_subtype.mp hg
    · intro he
      have hn : e∉drop := by
        intro h
        have he2 := (S.two_form e (hd h)).1
        have he3 := (S.high_avoid e he).1
        omega
      exact Finset.mem_image.mpr ⟨⟨e,hn⟩,Finset.mem_subtype.mpr he,rfl⟩
  calc
    _ = ∑ e∈(S.avoid.subtype (fun e => e∉drop)).image Subtype.val,w e := by
      symm
      exact Finset.sum_image (fun _ _ _ _ HH => Subtype.ext HH)
    _ = _ := by rw [HE]

#print axioms ActualStarPartition.gain_restrict_two
#print axioms ActualStarPartition.gain_avoiding_mass_unchanged
end
end FKS
