import Suite.FKSGroupCapacityPlaneBudget

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P G : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P] [DecidableEq G]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- No duplicate projected original label remains when every positive
piece has an actual supported plane. -/
theorem CloneRefinement.origin_bijective_of_supported_planes (C : CloneRefinement ed cap x U P)
    (label : P→G) (hpos : ∀ e,0<x e)
    (hdis : ∀ p q,label p≠label q→Disjoint (C.cloned p) (C.cloned q))
    (S : ∀ c,SupportedPlane (fun p : {p // label p=c} => C.cloned p.1) (fun p => C.weight p.1)) :
    Function.Bijective C.origin := by
  refine ⟨?_,fun e => C.origin_surjective_on_positive e (hpos e)⟩
  intro p q H
  obtain ⟨hl,hL⟩ := C.same_origin_same_plane_and_line label hdis S p q H
  let p' : {j // label j=label p} := ⟨p,rfl⟩
  let q' : {j // label j=label p} := ⟨q,hl.symm⟩
  by_contra Hne
  have Hne' : p'≠q' := fun H' => Hne (congrArg Subtype.val H')
  have H₁ := (S (label p)).line_intersection p' q' Hne'
  change (C.cloned p∩C.cloned q).card=1 at H₁
  rw [← hL,Finset.inter_self] at H₁
  have H₂ := (S (label p)).rank_exact p'
  change (C.cloned p).card=(S (label p)).k at H₂
  have H₃ := (S (label p)).two_le
  omega

theorem SupportedPlane.has_avoiding_line (S : SupportedPlane ed x) (v : V) :
    ∃ e,v∉ed e := by
  classical
  by_contra! H
  have hv : v∈usedVertices ed := by
    have Hp : 0<Fintype.card E := by
      rw [S.label_count]
      omega
    letI : Nonempty E := Fintype.card_pos_iff.mp Hp
    obtain ⟨e⟩ := ‹Nonempty E›
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,H e⟩
  have Hrow : vertexRow ed v=Finset.univ := by
    ext e
    simp [vertexRow,H e]
  have HC := (S.tight_points v hv).1
  rw [Hrow,Finset.card_univ,S.label_count] at HC
  have hK : 1≤S.k-1 := by have := S.two_le; omega
  have hM := Nat.mul_le_mul_left S.k hK
  simp only [Nat.mul_one] at hM
  omega

theorem SupportedPlane.two_lines_at_point (S : SupportedPlane ed x)
    (v : V) (hv : v∈usedVertices ed) :
    ∃ a d,a≠d ∧ v∈ed a ∧ v∈ed d ∧ ∀ w,w∈ed a→w∈ed d→w=v := by
  classical
  have HC := (S.tight_points v hv).1
  have H₂ : 1<(vertexRow ed v).card := by rw [HC]; exact S.two_le
  obtain ⟨a,ha,d,hd,had⟩ := Finset.one_lt_card.mp H₂
  have ha' : v∈ed a := (Finset.mem_filter.mp ha).2
  have hd' : v∈ed d := (Finset.mem_filter.mp hd).2
  refine ⟨a,d,had,ha',hd',?_⟩
  intro w hwa hwd
  obtain ⟨p,Hp⟩ := Finset.card_eq_one.mp (S.line_intersection a d had)
  have H1 : v∈ed a∩ed d := Finset.mem_inter.mpr ⟨ha',hd'⟩
  have H2 : w∈ed a∩ed d := Finset.mem_inter.mpr ⟨hwa,hwd⟩
  rw [Hp,Finset.mem_singleton] at H1 H2
  exact H2.trans H1.symm

#print axioms CloneRefinement.origin_bijective_of_supported_planes
#print axioms SupportedPlane.has_avoiding_line
#print axioms SupportedPlane.two_lines_at_point
end
end FKS
