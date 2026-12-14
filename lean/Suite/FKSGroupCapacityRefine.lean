import Suite.FKSGroupCapacityProduct

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The finite fractional allocation after packing the designated jobs.
Each edge has one unsplit anchor; its positive allocations at other
vertices can use arbitrarily many of that vertex's slots. -/
structure AnchoredAllocation (ed : E → Finset V) (cap : V → ℕ) (x : E → ℝ) where
  anchor : E → V
  anchor_mem : ∀ e, anchor e ∈ ed e
  anchor_slot : ∀ e, Fin (cap (anchor e))
  allowed : ∀ e : E, ∀ v : V, Finset (Fin (cap v))
  anchor_allowed : ∀ e, allowed e (anchor e) ⊆ {anchor_slot e}
  mass : ∀ e : E, ∀ v : V, Fin (cap v) → ℝ
  nonneg : ∀ e v j, 0 ≤ mass e v j
  incidence_mass : ∀ e v, v ∈ ed e → (∑ j ∈ allowed e v, mass e v j)=x e
  slot_load : ∀ v (j : Fin (cap v)),
    (∑ e ∈ Finset.univ.filter (fun e => v ∈ ed e),
      if j∈allowed e v then mass e v j else 0) ≤ 1

variable {ed : E → Finset V} {cap : V → ℕ} {x : E → ℝ}

abbrev CapacityClone (cap : V → ℕ) := Sigma fun v => Fin (cap v)

abbrev AnchoredAllocation.PieceChoice (A : AnchoredAllocation ed cap x) (e : E) :=
  ∀ v : ↥(ed e), ↥(A.allowed e v.1)

abbrev AnchoredAllocation.Piece (A : AnchoredAllocation ed cap x) :=
  Sigma A.PieceChoice

theorem AnchoredAllocation.incidence_univ_sum (A : AnchoredAllocation ed cap x)
    (e : E) (v : ↥(ed e)) :
    (∑ j : ↥(A.allowed e v.1), A.mass e v.1 j.1)=x e := by
  rw [← Finset.sum_subtype (A.allowed e v.1) (fun _ => Iff.rfl)]
  exact A.incidence_mass e v.1 v.2

private theorem AnchoredAllocation.piece_mass_exists (A : AnchoredAllocation ed cap x)
    (hx : ∀ e, 0 ≤ x e) (e : E) :
    ∃ m : A.PieceChoice e → ℝ, (∀ σ, 0 ≤ m σ) ∧ (∑ σ,m σ)=x e ∧
      ∀ v : ↥(ed e), ∀ j : ↥(A.allowed e v.1),
        (∑ σ, if σ v=j then m σ else 0)=A.mass e v.1 j.1 := by
  classical
  exact normalized_product_refinement (Slot := fun v : ↥(ed e) => ↥(A.allowed e v.1)) (x e) (hx e)
    (fun v j => A.mass e v.1 j.1) (fun v j => A.nonneg e v.1 j.1)
    (A.incidence_univ_sum e)

def AnchoredAllocation.pieceMass (A : AnchoredAllocation ed cap x)
    (hx : ∀ e, 0 ≤ x e) (p : A.Piece) : ℝ :=
  (A.piece_mass_exists hx p.1).choose p.2

def AnchoredAllocation.cloned (A : AnchoredAllocation ed cap x) (p : A.Piece) : Finset (CapacityClone cap) :=
  Finset.univ.image (fun v : ↥(ed p.1) => ⟨v.1,(p.2 v).1⟩)

theorem AnchoredAllocation.cloned_proj (A : AnchoredAllocation ed cap x) (p : A.Piece) :
    (A.cloned p).image Sigma.fst = ed p.1 := by
  rw [AnchoredAllocation.cloned,Finset.image_image]
  ext v
  simp

theorem AnchoredAllocation.cloned_rank (A : AnchoredAllocation ed cap x) (p : A.Piece) :
    (A.cloned p).card = (ed p.1).card := by
  unfold AnchoredAllocation.cloned
  rw [Finset.card_image_of_injective]
  · simp
  · intro v w H
    exact Subtype.ext (congrArg Sigma.fst H)

theorem AnchoredAllocation.cloned_anchor (A : AnchoredAllocation ed cap x) (p : A.Piece) :
    (⟨A.anchor p.1,A.anchor_slot p.1⟩ : CapacityClone cap) ∈ A.cloned p := by
  let v : ↥(ed p.1) := ⟨A.anchor p.1,A.anchor_mem p.1⟩
  have H : (p.2 v).1 ∈ ({A.anchor_slot p.1} : Finset (Fin (cap (A.anchor p.1)))) :=
    A.anchor_allowed p.1 (p.2 v).2
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by rw [Finset.mem_singleton] at H; simp [v,H]⟩

theorem capacityClone_slots (cap : V → ℕ) (v : V) :
    (Finset.univ.filter (fun u : CapacityClone cap => u.1=v)).card = cap v := by
  classical
  have H : (Finset.univ.filter (fun u : CapacityClone cap => u.1=v)) =
      (Finset.univ : Finset (Fin (cap v))).image (Sigma.mk v) := by
    ext u
    rcases u with ⟨w,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro H
      subst w
      exact ⟨j,rfl⟩
    · rintro ⟨i,H⟩
      exact (congrArg Sigma.fst H).symm
  rw [H,Finset.card_image_of_injective]
  · simp
  · intro i j H
    exact eq_of_heq (Sigma.mk.inj_iff.mp H).2

/-- If an original edge meets the vertex and this slot is available, the
clone occurs precisely on the corresponding coordinate class. -/
theorem AnchoredAllocation.mem_cloned_iff (A : AnchoredAllocation ed cap x)
    (e : E) (σ : A.PieceChoice e) (v : V) (j : Fin (cap v))
    (hv : v ∈ ed e) (hj : j ∈ A.allowed e v) :
    (⟨v,j⟩ : CapacityClone cap) ∈ A.cloned ⟨e,σ⟩ ↔
      σ ⟨v,hv⟩ = ⟨j,hj⟩ := by
  classical
  constructor
  · intro H
    obtain ⟨w,_,H⟩ := Finset.mem_image.mp H
    have hv' : w.1=v := congrArg Sigma.fst H
    have Hw : w = ⟨v,hv⟩ := Subtype.ext hv'
    subst w
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp H).2)
  · intro H
    refine Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_univ _,?_⟩
    change (⟨v,(σ ⟨v,hv⟩).1⟩ : CapacityClone cap) = ⟨v,j⟩
    simp [H]

theorem AnchoredAllocation.cloned_slot_mass (A : AnchoredAllocation ed cap x)
    (hx : ∀ e, 0 ≤ x e) (e : E) (v : V) (j : Fin (cap v)) :
    (∑ σ : A.PieceChoice e,
      if (⟨v,j⟩ : CapacityClone cap) ∈ A.cloned ⟨e,σ⟩ then A.pieceMass hx ⟨e,σ⟩ else 0) =
      if v ∈ ed e ∧ j∈A.allowed e v then A.mass e v j else 0 := by
  classical
  by_cases hv : v ∈ ed e
  · by_cases hj : j ∈ A.allowed e v
    · rw [if_pos ⟨hv,hj⟩]
      simp_rw [A.mem_cloned_iff e _ v j hv hj]
      exact (A.piece_mass_exists hx e).choose_spec.2.2 ⟨v,hv⟩ ⟨j,hj⟩
    · rw [if_neg (fun H => hj H.2)]
      apply Finset.sum_eq_zero
      intro σ _
      apply if_neg
      intro H
      obtain ⟨w,_,H⟩ := Finset.mem_image.mp H
      have Hw : w = ⟨v,hv⟩ := Subtype.ext (congrArg Sigma.fst H)
      subst w
      have Hj : (σ ⟨v,hv⟩).1=j := eq_of_heq (Sigma.mk.inj_iff.mp H).2
      exact hj (Hj ▸ (σ ⟨v,hv⟩).2)
  · rw [if_neg (fun H => hv H.1)]
    apply Finset.sum_eq_zero
    intro σ _
    apply if_neg
    intro H
    obtain ⟨w,_,H⟩ := Finset.mem_image.mp H
    have Hw : w.1=v := congrArg Sigma.fst H
    exact hv (Hw ▸ w.2)

/-- Form a rank-preserving clone refinement from valid fractional
incidence allocations with one designated unsplit slot per edge. -/
def AnchoredAllocation.buildRefinement (A : AnchoredAllocation ed cap x)
    (hx : ∀ e, 0 ≤ x e) : CloneRefinement ed cap x (CapacityClone cap) A.Piece where
  vertex := Sigma.fst
  origin := Sigma.fst
  cloned := A.cloned
  weight := A.pieceMass hx
  cap_slots := fun v => (capacityClone_slots cap v).le
  origin_proj := A.cloned_proj
  origin_rank := A.cloned_rank
  origin_unsplit := by
    intro p q H
    intro hd
    let u : CapacityClone cap := ⟨A.anchor p.1,A.anchor_slot p.1⟩
    change p.1=q.1 at H
    have HE : u = (⟨A.anchor q.1,A.anchor_slot q.1⟩ : CapacityClone cap) :=
      congrArg (fun e => (⟨A.anchor e,A.anchor_slot e⟩ : CapacityClone cap)) H
    have hq : u ∈ A.cloned q := HE.symm ▸ A.cloned_anchor q
    exact Finset.disjoint_left.mp hd (A.cloned_anchor p) hq
  weight_feasible := by
    classical
    refine ⟨fun p => (A.piece_mass_exists hx p.1).choose_spec.1 p.2,?_⟩
    intro u
    obtain ⟨v,j⟩ := u
    rw [Finset.sum_filter,Fintype.sum_sigma]
    change (∑ e, ∑ σ : A.PieceChoice e,
      if (⟨v,j⟩ : CapacityClone cap) ∈ A.cloned ⟨e,σ⟩ then A.pieceMass hx ⟨e,σ⟩ else 0) ≤ 1
    simp_rw [A.cloned_slot_mass hx]
    have HL := A.slot_load v j
    rw [Finset.sum_filter] at HL
    convert HL using 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : v ∈ ed e <;> simp [H]
  weight_sum := by
    classical
    intro e
    rw [Finset.sum_filter,Fintype.sum_sigma]
    have H (g : E) :
        (∑ σ : A.PieceChoice g, if g=e then A.pieceMass hx ⟨g,σ⟩ else 0) =
          if g=e then x g else 0 := by
      by_cases H : g=e
      · simpa [H,AnchoredAllocation.pieceMass] using (A.piece_mass_exists hx g).choose_spec.2.1
      · simp [H]
    simp_rw [H]
    simp

#print axioms AnchoredAllocation.cloned_slot_mass
#print axioms AnchoredAllocation.buildRefinement
end
end FKS
