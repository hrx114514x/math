import Suite.RankV10ExteriorProjectionGraphConnected
import Mathlib.Logic.Relation
namespace PPTRank
open scoped BigOperators
/-- Exterior saturation makes the actual nonorthogonality relation connected,
in the precise finite-path sense needed to propagate a norm-one edge. -/
theorem saturated_exterior_nonorthogonal_graph_reachable
    {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J]
    (n : J → ℕ) (v : ∀ j, Fin (n j) → I → ℂ)
    (hON : ∀ j a b, coordinateHermitianPairing (v j a) (v j b) = if a=b then 1 else 0)
    (hCross : ∀ i j, i ≠ j → ∀ a b : Fin (n i), ∀ c d : Fin (n j),
      coordinateHermitianPairing (v i a) (v j c) * coordinateHermitianPairing (v i b) (v j d) =
      coordinateHermitianPairing (v i a) (v j d) * coordinateHermitianPairing (v i b) (v j c))
    (hCount : (∑ j, (n j).choose 2) = (Fintype.card I).choose 2)
    (r : J → J → Prop) (sym : Symmetric r) (pos : ∀ j, 0<n j)
    (hZero : ∀ i j, ¬ r i j → ∀ a : Fin (n i), ∀ b : Fin (n j),
      coordinateHermitianPairing (v i a) (v j b)=0)
    (i j : J) : Relation.ReflTransGen r i j := by
  classical
  let c (k : J) := decide (Relation.ReflTransGen r i k)
  have hCut (p q : J) (hne : c p≠c q) : ¬ r p q := by
    intro h
    apply hne
    have H : Relation.ReflTransGen r i p ↔ Relation.ReflTransGen r i q :=
      ⟨fun hp => hp.tail h,fun hq => hq.tail (sym h)⟩
    simp only [c, H]
  have he := saturated_exterior_partition_forbids_orthogonal_component_cut n v hON hCross
    hCount c (fun p q hp => hZero p q (hCut p q hp)) i j ⟨0,pos i⟩ ⟨0,pos j⟩
  have hi : c i=true := decide_eq_true (Relation.ReflTransGen.refl)
  exact of_decide_eq_true (he.symm.trans hi)

/-- A single unit edge propagates over any nonorthogonal finite path
once the local angular equality at a unit incident edge is known. -/
theorem unit_edge_propagates_along_reachable
    {J : Type*} (r u : J → J → Prop) (s : Symmetric u)
    (hLocal : ∀ a b c, u a b → r a c → u a c)
    (i j k : J) (hu : u i j) (hk : Relation.ReflTransGen r i k) :
    ∃ l, u k l := by
  induction hk with
  | refl => exact ⟨j,hu⟩
  | tail path edge ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨_, s (hLocal _ l _ hl edge)⟩
#print axioms saturated_exterior_nonorthogonal_graph_reachable
#print axioms unit_edge_propagates_along_reachable
end PPTRank
