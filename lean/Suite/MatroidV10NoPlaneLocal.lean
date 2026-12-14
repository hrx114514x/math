import Suite.MatroidV10PlaneCompletion

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

/-- With no projective plane, every intersecting partite family loses at
    least 1/(2d−1), even for arbitrary nonnegative feasible weights. -/
theorem partite_group_deficit_without_plane {E V C : Type}
    [Fintype E] [Fintype V] [Fintype C] [DecidableEq E] [DecidableEq V] [DecidableEq C]
    (edge : E → Finset V) (col : V → C)
    (d : ℕ) (hd : 2 ≤ d) (hColors : Fintype.card C=d+1)
    (hEdge : ∀ e, (edge e).card=d+1)
    (hColor : ∀ e c, ∃! v, v ∈ edge e ∧ col v=c)
    (hInt : ∀ e g, ∃ v, v∈edge e ∧ v∈edge g)
    (x : E → ℝ) (hx : x ∈ FKS.fracSet edge)
    (hNo : ¬HasFiniteProjectivePlane d) :
    1/(2*(d:ℝ)-1) ≤ (d:ℝ)-∑ e : E,x e := by
  classical
  apply le_of_not_gt
  intro h
  obtain ⟨z,hz,hTotal,hSupp,hUnif,hLin,hAll,hPoints,hPair⟩ :=
    near_extremal_partite_family_is_exact_plane edge col d hd hColors hEdge hColor hInt x hx (by linarith)
  let U := {e : E // 0<z e}
  let A (e : U) := edge e.val
  apply hNo
  apply complete_truncated_projective_plane A col d hColors hSupp (fun e => hEdge e.val)
    (fun e => hColor e.val) (fun e f h => hLin e.val f.val e.property f.property
      (fun he => h (Subtype.ext he))) hPoints
  rintro a b ⟨e,he⟩ ⟨f,hf⟩ hne
  obtain ⟨g,hg,hUni⟩ := hPair a b ⟨e.val,e.property,he⟩ ⟨f.val,f.property,hf⟩ hne
  refine ⟨⟨g,hg.1⟩,hg.2,?_⟩
  intro v hv
  exact Subtype.ext (hUni v.val ⟨v.property,hv⟩)

#print axioms partite_group_deficit_without_plane
end
end MatroidBounds
