import Suite.FKSSamplingPlaneContract
import Suite.FKSSamplingPlaneActualRestore
import Suite.FKSGroupCapacityRealThinning

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem contractPlane_matching_lifts (ed : E→Finset V) (S : Finset E)
    (m : Finset {e : E // e∉S})
    (hm : Matching (fun e => contractPlaneEdge ed S e.val) m) :
    Matching ed (m.map ⟨Subtype.val,Subtype.val_injective⟩) ∧
      Disjoint (m.map ⟨Subtype.val,Subtype.val_injective⟩) S ∧
      (planeTouchSet ed S (m.map ⟨Subtype.val,Subtype.val_injective⟩)).card≤1 := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro e he f hf hNe
    obtain ⟨e',he',rfl⟩ := Finset.mem_map.mp he
    obtain ⟨f',hf',rfl⟩ := Finset.mem_map.mp hf
    have HM := hm e' he' f' hf' (fun H => hNe (congrArg Subtype.val H))
    apply Finset.disjoint_left.mpr
    intro v hE hF
    by_cases hv : v∈planeGround ed S
    · exact (Finset.disjoint_left.mp HM)
        ((none_mem_contractPlaneEdge ed S _).mpr ⟨v,Finset.mem_inter.mpr ⟨hv,hE⟩⟩)
        ((none_mem_contractPlaneEdge ed S _).mpr ⟨v,Finset.mem_inter.mpr ⟨hv,hF⟩⟩)
    · exact (Finset.disjoint_left.mp HM)
        ((some_mem_contractPlaneEdge ed S _ v).mpr ⟨hE,hv⟩)
        ((some_mem_contractPlaneEdge ed S _ v).mpr ⟨hF,hv⟩)
  · apply Finset.disjoint_left.mpr
    intro e he hE
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
    exact f.property hE
  · apply Finset.card_le_one.mpr
    intro e he f hf
    have ⟨hEm,hEt⟩ := Finset.mem_filter.mp he
    have ⟨hFm,hFt⟩ := Finset.mem_filter.mp hf
    obtain ⟨e',he',rfl⟩ := Finset.mem_map.mp hEm
    obtain ⟨f',hf',rfl⟩ := Finset.mem_map.mp hFm
    by_cases H : e'=f'
    · exact congrArg Subtype.val H
    · exact ((Finset.disjoint_left.mp (hm e' he' f' hf' H))
        ((none_mem_contractPlaneEdge ed S _).mpr hEt)
        ((none_mem_contractPlaneEdge ed S _).mpr hFt)).elim

theorem contractPlane_law_lifts (ed : E→Finset V) (S : Finset E)
    (p : Finset {e : E // e∉S}→ℝ)
    (hp : Law (fun e => contractPlaneEdge ed S e.val) p) :
    ∃ r, Law ed r ∧ (∀ e : {e : E // e∉S},marginal r e.val=marginal p e) ∧
      ∀ m,0<r m → Disjoint m S ∧ (planeTouchSet ed S m).card≤1 := by
  classical
  let X := {e : E // e∉S}
  let I : X ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let s (m : Finset X) := m.map I
  let r := pushWeights s p
  refine ⟨r,pushWeights_law ed s p hp.1 hp.2.1
    (fun m hm => (contractPlane_matching_lifts ed S m (hp.2.2 m hm)).1),?_,?_⟩
  · intro e
    rw [pushWeights_marginal]
    unfold marginal
    have H (m : Finset X) : e.val∈s m ↔ e∈m := by
      constructor
      · intro h
        obtain ⟨f,hf,hEq⟩ := Finset.mem_map.mp h
        have H : f=e := Subtype.ext hEq
        simpa only [H] using hf
      · intro h
        exact Finset.mem_map.mpr ⟨e,h,rfl⟩
    simp only [H]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : e∈t <;> simp [ht]
  · intro m hm
    have H : ∃ t, s t=m ∧ 0<p t := by
      by_cases h' : ∃ t, s t=m ∧ 0<p t
      · exact h'
      · exfalso
        have hT (t : Finset X) : (if s t=m then p t else 0)=0 := by
          by_cases H : s t=m
          · rw [if_pos H]
            exact le_antisymm (le_of_not_gt (fun hh => h' ⟨t,H,hh⟩)) (hp.1 t)
          · exact if_neg H
        unfold r pushWeights at hm
        simp only [hT,Finset.sum_const_zero,lt_self_iff_false] at hm
    obtain ⟨t,rfl,hP⟩ := H
    exact (contractPlane_matching_lifts ed S t (hp.2.2 t hP)).2

/-- One genuine contraction/restoration step of the sampling manuscript.
    A solution for the contracted hypergraph with unchanged fractional
    values suffices, by exact thinning to the original rank demands.
    This is a construction theorem, not a runtime claim. -/
theorem one_near_plane_contraction_restoration (ed : E→Finset V) (x : E→ℝ)
    (S : Finset E) (k : ℕ) (he : ∀ e,(ed e).Nonempty) (hS : S.Nonempty) (hx : Feasible ed x)
    (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k)
    (hline : ∀ e∈S, (k:ℝ)*(rankFactor k-∑ j∈S,x j)≤edgeMass ed x e)
    (p : Finset {e : E // e∉S}→ℝ) (hp : Law (fun e => contractPlaneEdge ed S e.val) p)
    (hMarg : ∀ e : {e : E // e∉S}, marginal p e =
        discount (contractPlaneEdge ed S e.val).card*x e.val) :
    ∃ r,Law ed r ∧ ∀ e,marginal r e=edgeMass ed x e := by
  classical
  let X := {e : E // e∉S}
  let E' (e : X) := contractPlaneEdge ed S e.val
  let y (e : X) := edgeMass ed x e.val
  have hY0 (e : X) : 0≤y e := mul_nonneg
    (sampling_discount_nonneg (Finset.card_pos.mpr (he e.val))) (hx.1 e.val)
  have hY (e : X) : y e≤marginal p e := by
    rw [hMarg]
    exact mul_le_mul_of_nonneg_right
      (sampling_discount_le (Finset.card_pos.mpr (contractPlaneEdge_nonempty ed S e.val (he e.val)))
        (contractPlaneEdge_card_le ed S e.val)) (hx.1 e.val)
  obtain ⟨q,hq,hqY⟩ := matching_law_thin_to_targets E' p hp y (fun e => ⟨hY0 e,hY e⟩)
  obtain ⟨r,hr,hy,hs⟩ := contractPlane_law_lifts ed S q hq
  have hz (e : E) (he : e∉S) : marginal r e=edgeMass ed x e :=
    (hy ⟨e,he⟩).trans (hqY ⟨e,he⟩)
  exact actual_near_plane_restore_law ed x S k hx he hS P hK r hr
    (fun m h => (hs m h).1) (fun m h => (hs m h).2) hz hline

#print axioms one_near_plane_contraction_restoration
end
end FKS
