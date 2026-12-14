import Suite.FKSGroupCapacityPlaneProject

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]

/-- A geometric projective plane on actual positive labels, irrespective
of the original values at those labels. The constant weights build the
standard projective-plane certificate, not a saturation assumption on x. -/
def HasPositiveLiteralPlane (ed : E→Finset V) (x : E→ℝ) (e : E) : Prop :=
  ∃ T : Finset E,e∈T ∧ (∀ f∈T,0<x f) ∧
    ∃ k : ℕ,Nonempty (SupportedPlane (fun f : T => ed f.1) (fun _ => 1/(k:ℝ)))

variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- Positive clone-origin projection preserves membership in a real
plane. Thus no-plane labels remain no-plane at every positive clone
piece, as required for the integer-capacity relative-gain transfer. -/
theorem CloneRefinement.literal_plane_projects (C : CloneRefinement ed cap x U P)
    (p : P) (H : HasPositiveLiteralPlane C.cloned C.weight p) :
    HasPositiveLiteralPlane ed x (C.origin p) := by
  classical
  obtain ⟨T,hp,hPos,k,⟨S⟩⟩ := H
  let line (a : T) := C.cloned a.1
  let Z := usedVertices line
  have Hφ : Set.InjOn C.vertex (Z : Set U) := by
    intro a ha b hb HE
    by_cases H : a=b
    · exact H
    · exfalso
      obtain ⟨r,hr,_⟩ := S.unique_line a b ha hb H
      exact H (C.vertex_injOn_line r.1 hr.1 hr.2 HE)
  have HP := S.project_vertices line (fun _ => 1/(k:ℝ)) C.vertex Hφ
  let F := T.image C.origin
  let origin (a : T) : F := ⟨C.origin a.1,Finset.mem_image_of_mem _ a.2⟩
  have hInj : Function.Injective origin := by
    intro a b H
    by_contra Hne
    have HE : C.origin a.1=C.origin b.1 := congrArg Subtype.val H
    have hL : (line a).image C.vertex=(line b).image C.vertex := by
      change (C.cloned a.1).image C.vertex=(C.cloned b.1).image C.vertex
      rw [C.origin_proj,C.origin_proj,HE]
    have hZn (r : T) : line r⊆Z := by
      intro u hu
      exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,hu⟩
    have hE : line a=line b := by
      ext u
      constructor
      · intro hu
        have Hm := Finset.mem_image_of_mem C.vertex hu
        rw [hL] at Hm
        obtain ⟨v,hv,Hvu⟩ := Finset.mem_image.mp Hm
        simpa only [Hφ (hZn b hv) (hZn a hu) Hvu] using hv
      · intro hu
        have Hm := Finset.mem_image_of_mem C.vertex hu
        rw [← hL] at Hm
        obtain ⟨v,hv,Hvu⟩ := Finset.mem_image.mp Hm
        simpa only [Hφ (hZn a hv) (hZn b hu) Hvu] using hv
    have Hs := S.line_intersection a b Hne
    change (line a∩line b).card=1 at Hs
    rw [← hE,Finset.inter_self] at Hs
    have Hrank : (line a).card=S.k := S.rank_exact a
    have H₂ := S.two_le
    omega
  have hSurj : Function.Surjective origin := by
    intro e
    obtain ⟨a,ha,H⟩ := Finset.mem_image.mp e.2
    exact ⟨⟨a,ha⟩,Subtype.ext H⟩
  let Eqv : T ≃ F := Equiv.ofBijective origin ⟨hInj,hSurj⟩
  have HD : (fun e : F => (line (Eqv.symm e)).image C.vertex)=(fun e => ed e.1) := by
    funext e
    rw [C.origin_proj]
    exact congrArg ed (congrArg Subtype.val (Eqv.apply_symm_apply e))
  refine ⟨F,Finset.mem_image_of_mem _ hp,?_,k,?_⟩
  · intro e he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    have Hq : q∈Finset.univ.filter (fun a => C.origin a=C.origin q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have H₁ := Finset.single_le_sum (f:=C.weight) (fun a _ => C.weight_feasible.1 a) Hq
    rw [C.weight_sum] at H₁
    exact (hPos q hq).trans_le H₁
  · have HX := HP.reindex _ _ Eqv.symm
    change SupportedPlane (fun e : F => (line (Eqv.symm e)).image C.vertex) (fun _ => 1/(k:ℝ)) at HX
    rw [HD] at HX
    exact ⟨HX⟩

theorem CloneRefinement.no_literal_plane_lifts (C : CloneRefinement ed cap x U P)
    (p : P) (h : ¬HasPositiveLiteralPlane ed x (C.origin p)) :
    ¬HasPositiveLiteralPlane C.cloned C.weight p :=
  fun H => h (C.literal_plane_projects p H)

#print axioms CloneRefinement.literal_plane_projects
end
end FKS
