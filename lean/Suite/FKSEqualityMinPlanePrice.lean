import Suite.FKSEqualityMinPlaneWeights

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem min_plane_pair_intersect (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (x : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hx : x ∈ optimalFracFace ed w M) (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card)
    (f g : E) (hf : minPlaneMember ed e f) (hg : minPlaneMember ed e g) :
    (ed f ∩ ed g).Nonempty := by
  classical
  have he (j : E) : (ed j).Nonempty := Finset.card_pos.mp (by have H := hrank j; omega)
  have hEx := optimalFracFace_extreme ed w M he ht ⟨x,hx⟩
  obtain ⟨z,hz⟩ := (optimalFracFace_compact ed w M he).extremePoints_nonempty ⟨x,hx⟩
  obtain ⟨L,a,b,ha,heq,⟨P,hK⟩,hClass,hIso,hCover⟩ :=
    basic_min_plane_member_iff ed w M z hrank hw ht (hEx.extremePoints_subset_extremePoints hz)
      hz.1.2 e hmin
  obtain ⟨i,hi,hif⟩ := hCover f hf
  obtain ⟨j,hj,hjg⟩ := hCover g hg
  by_cases h : i=j
  · rw [← hif,← hjg, h,Finset.inter_self]
    exact he j.val
  · have hn : (⟨i,hi⟩ : {i // L i=.inl b}) ≠ ⟨j,hj⟩ := fun H => h (congrArg Subtype.val H)
    apply Finset.card_pos.mp
    rw [← hif,← hjg]
    have H := P.line_intersection ⟨i,hi⟩ ⟨j,hj⟩ hn
    exact (show 0 < 1 by decide).trans_eq H.symm

theorem min_plane_constant_price (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (x : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hx : x ∈ optimalFracFace ed w M) (hxpos : ∀ e, 0 < x e)
    (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card)
    (f g : E) (hf : minPlaneMember ed e f) (hg : minPlaneMember ed e g) :
    w f=w g := by
  classical
  have he (j : E) : (ed j).Nonempty := Finset.card_pos.mp (by have H := hrank j; omega)
  let L (j : E) : Unit ⊕ E := if minPlaneMember ed e j then .inl () else .inr j
  have hcl : CliquePartition ed L := by
    intro i j hij
    by_cases hi : minPlaneMember ed e i <;> by_cases hj : minPlaneMember ed e j
    · exact min_plane_pair_intersect ed w M x hrank hw ht hx e hmin i j hi hj
    · simp [L,hi,hj] at hij
    · simp [L,hi,hj] at hij
    · have h : i=j := by simpa [L,hi,hj] using hij
      rw [h,Finset.inter_self]
      exact he j
  have hIso (i j : E) (hi : L i=.inl ()) (hj : L j≠.inl ()) : Disjoint (ed i) (ed j) := by
    have hi' : minPlaneMember ed e i := by by_contra H; simp [L,H] at hi
    have hj' : ¬ minPlaneMember ed e j := by intro H; exact hj (by simp [L,H])
    exact min_plane_disjoint_outside ed w M x hrank hw ht hx e hmin i j hi' hj' (hxpos j)
  obtain ⟨p,hp,hy⟩ := general_nonuniform_FKS ed he x hx.1
  have hm : objective w (marginal p)=M := by
    rw [show marginal p=edgeMass ed x from funext hy,← adjustedPrice_eval]
    exact hx.2
  have hMax (s : Finset E) (hs : 0 < p s) : MaximalWeight ed w s := by
    refine ⟨hp.2.2 s hs,fun t ht' => ?_⟩
    change matchingScore w t ≤ matchingScore w s
    rw [law_score_equal_on_support ed w M p hp ht hm s hs]
    exact ht t ht'
  exact isolated_clique_price_eq ed x w p L (.inl ()) hcl hIso he hp hy hxpos hMax
    f g (by simp [L,hf]) (by simp [L,hg])

#print axioms min_plane_constant_price
end
end FKS
