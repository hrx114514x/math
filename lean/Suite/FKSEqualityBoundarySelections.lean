import Suite.FKSEqualityBoundaryPrice

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The genuine equality plane partition has every independent choice
    of one line per plane co-optimal, not only the draws from its law. -/
theorem EqualityBoundaryLaw.actual_plane_selection_optimal {ed : E → Finset V}
    (d : EqualityBoundaryLaw ed) (v₀ : V)
    (he : ∀ e, (ed e).Nonempty) (s : Finset E) (hs : 0 < d.law s)
    (c : E → Option V) (hc : c ∈ (d.assignment he s hs).allTieChoices)
    (choose : (↥s) → E)
    (hchoose : ∀ f, (d.assignment he s hs).partLabel c (choose f)=.inl f.val) :
    MaximalWeight ed d.w (Finset.univ.image choose) ∧
      matchingScore d.w (Finset.univ.image choose)=matchingScore d.w s := by
  classical
  let A := d.assignment he s hs
  let L := A.partLabel c
  obtain ⟨_,_,hd,hW⟩ := d.actual_plane_partition v₀ he s hs c hc
  have Li (i : ↥s) : L i.val = .inl i.val := A.partLabel_pivot c he d.weight_pos
    (d.maximizing s hs).1 i.property
  have hw (i : ↥s) : d.w (choose i)=d.w i.val := hW _ _ ((hchoose i).trans (Li i).symm)
  have hi : Function.Injective choose := by
    intro i j h
    apply Subtype.ext
    have H := congrArg L h
    change L (choose i) = L (choose j) at H
    rw [show L (choose i)=.inl i.val from hchoose i,
      show L (choose j)=.inl j.val from hchoose j] at H
    exact Sum.inl.inj H
  have hm : Matching ed (Finset.univ.image choose) := by
    intro e he' f hf' hne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hf'
    apply hd
    intro H
    change L (choose a)=L (choose b) at H
    rw [show L (choose a)=.inl a.val from hchoose a,
      show L (choose b)=.inl b.val from hchoose b] at H
    exact hne (congrArg choose (Subtype.ext (Sum.inl.inj H)))
  have H : matchingScore d.w (Finset.univ.image choose)=matchingScore d.w s := by
    unfold matchingScore
    rw [Finset.sum_image (fun a _ b _ h => hi h)]
    simp_rw [hw]
    exact (Finset.sum_subtype s (fun _ => Iff.rfl) d.w).symm
  refine ⟨⟨hm,fun t ht => ?_⟩,H⟩
  change matchingScore d.w t ≤ matchingScore d.w (Finset.univ.image choose)
  rw [H]
  exact (d.maximizing s hs).2 t ht

#print axioms EqualityBoundaryLaw.actual_plane_selection_optimal
end
end FKS
