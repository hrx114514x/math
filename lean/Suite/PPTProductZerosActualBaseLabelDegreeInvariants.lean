import Suite.PPTProductZerosInitialPolynomialInterpolation

namespace LeanSuite.PPTSlot
open scoped BigOperators
open MvPolynomial
noncomputable section
variable {B : Type} [Fintype B] [LinearOrder B]

def pencilSymLabel : PencilLabels B → Sym2 B
  | .inl i => s(i,i)
  | .inr p => s(p.val.1,p.val.2)

theorem pencil_sym_label_point (d : B → ℝ) (p : PencilLabels B) :
    seedSourceBaseZT d (pencilSymLabel p) = pencilPoint d p := by
  cases p with
  | inl i =>
    simp [pencilSymLabel, seedSourceBaseZT, seedSymInf, seedSymSup, pencilPoint]
  | inr p =>
    rcases p with ⟨⟨i,j⟩,h⟩
    change i < j at h
    simp [pencilSymLabel, seedSourceBaseZT, seedSymInf, seedSymSup, pencilPoint,
      min_eq_left h.le,max_eq_right h.le,ne_of_lt h]

theorem pencil_sym_label_bijective : Function.Bijective (@pencilSymLabel B _) := by
  constructor
  · intro p q E
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        simp only [pencilSymLabel,Sym2.mk_eq_mk_iff] at E
        exact congrArg Sum.inl (E.elim (congrArg Prod.fst) (congrArg Prod.fst))
      | inr q =>
        simp only [pencilSymLabel,Sym2.mk_eq_mk_iff] at E
        exact False.elim ((ne_of_lt q.property) (E.elim
          (fun h => (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
          (fun h => (congrArg Prod.snd h).symm.trans (congrArg Prod.fst h))))
    | inr p =>
      cases q with
      | inl j =>
        simp only [pencilSymLabel,Sym2.mk_eq_mk_iff] at E
        exact False.elim ((ne_of_lt p.property) (E.elim
          (fun h => (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
          (fun h => (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)))
      | inr q =>
        simp only [pencilSymLabel,Sym2.mk_eq_mk_iff] at E
        rcases E with E | E
        · exact congrArg Sum.inr (Subtype.ext E)
        · have e₁ : p.val.1 = q.val.2 := congrArg Prod.fst E
          have e₂ : p.val.2 = q.val.1 := congrArg Prod.snd E
          have h : p.val.1 < p.val.2 := p.property
          rw [e₁,e₂] at h
          exact False.elim ((not_lt_of_ge q.property.le) h)
  · intro q
    induction q using Sym2.ind with
    | _ i j =>
      rcases lt_trichotomy i j with h | h | h
      · exact ⟨.inr ⟨(i,j),h⟩,rfl⟩
      · subst j
        exact ⟨.inl i,rfl⟩
      · exact ⟨.inr ⟨(j,i),h⟩,Sym2.mk_eq_mk_iff.mpr (Or.inr rfl)⟩

/-- Interpolation on the actual monodromy labels, not an independent
re-indexed copy of the base locus. -/
theorem seed_actual_labels_base_evaluation_surjective (d : B → ℝ)
    (dp : ∀ k,0 < d k) (dh : Function.Injective d) (v : Sym2 B → ℝ) :
    ∃ P : MvPolynomial Bool ℝ, P.totalDegree ≤ Fintype.card B - 1 ∧
      ∀ q, pencilEval (seedSourceBaseZT d q) P = v q := by
  obtain ⟨P,hP,eP⟩ := pencil_base_evaluation_surjective d dp dh (v ∘ pencilSymLabel)
  refine ⟨P,hP,?_⟩
  intro q
  obtain ⟨p,rfl⟩ := pencil_sym_label_bijective.2 q
  rw [pencil_sym_label_point]
  exact eP p

theorem pencil_line_nonzero (d : B → ℝ) (i : B) : pencilAffineLine d i ≠ 0 := by
  intro h
  have E := pencil_eval_affine_line d i (1,0)
  rw [h, map_zero] at E
  simp [lineValue] at E
  have nn : 0 ≤ (d i)^2 := sq_nonneg _
  linarith only [E,nn]

def pencilLabelIncident (i : B) : PencilLabels B → Prop
  | .inl k => i=k
  | .inr p => i=p.val.1 ∨ i=p.val.2

theorem pencil_line_vanish_incident (d : B → ℝ) (i : B) (p : PencilLabels B)
    (h : pencilLabelIncident i p) :
    pencilEval (pencilPoint d p) (pencilAffineLine d i) = 0 := by
  rw [pencil_eval_affine_line]
  cases p with
  | inl k =>
    change i=k at h
    rw [line_on_singleton,h,sub_self,zero_mul]
  | inr p =>
    change i=p.val.1 ∨ i=p.val.2 at h
    rcases h with h | h
    · rw [line_on_pair,h,sub_self,zero_mul]
    · rw [line_on_pair,h,sub_self,mul_zero]

/-- The degree-card J product of the true pencil lines is a nonzero
kernel witness on any selected label family supported on those lines. -/
theorem pencil_base_incidence_degree_obstruction (d : B → ℝ) (J : Finset B)
    (S : Set (PencilLabels B))
    (cover : ∀ p ∈ S, ∃ i ∈ J, pencilLabelIncident i p) :
    ∃ P : MvPolynomial Bool ℝ, P ≠ 0 ∧ P.totalDegree ≤ J.card ∧
      ∀ p ∈ S, pencilEval (pencilPoint d p) P = 0 := by
  classical
  refine ⟨∏ i ∈ J, pencilAffineLine d i, Finset.prod_ne_zero_iff.mpr
      (fun i _ => pencil_line_nonzero d i),?_,?_⟩
  · apply (totalDegree_finset_prod J _).trans
    calc
      (∑ i ∈ J, (pencilAffineLine d i).totalDegree) ≤ ∑ _ ∈ J, (1:ℕ) :=
        Finset.sum_le_sum (fun i _ => pencil_line_degree_le d i)
      _ = J.card := by simp
  · intro p hp
    obtain ⟨i,hi,hinc⟩ := cover p hp
    rw [map_prod]
    exact Finset.prod_eq_zero hi (pencil_line_vanish_incident d i p hinc)

/-- If three indices are in increasing order, one actual degree-one
configuration already has a nonzero vanishing polynomial on three
distinct labels. Thus the initial configuration is not full spark. -/
theorem pencil_base_degree_one_not_full_spark (d : B → ℝ)
    (i j k : B) (hij : i < j) (hik : i < k) (hjk : j ≠ k) :
    ∃ S : Finset (PencilLabels B), S.card = 3 ∧
      ∃ P : MvPolynomial Bool ℝ, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
        ∀ p ∈ S, pencilEval (pencilPoint d p) P = 0 := by
  classical
  let p : PencilLabels B := .inl i
  let q : PencilLabels B := .inr ⟨(i,j),hij⟩
  let r : PencilLabels B := .inr ⟨(i,k),hik⟩
  have qr : q ≠ r := by
    intro e
    apply hjk
    have e' := Sum.inr.inj e
    exact congrArg (fun t : PencilOff B => t.val.2) e'
  let S : Finset (PencilLabels B) := {p,q,r}
  have cS : S.card = 3 := by simp [S,p,q,r,qr,hjk]
  refine ⟨S,cS,pencilAffineLine d i,pencil_line_nonzero d i,pencil_line_degree_le d i,?_⟩
  intro w hw
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> apply pencil_line_vanish_incident
  · exact rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

#print axioms pencil_base_degree_one_not_full_spark
#print axioms seed_actual_labels_base_evaluation_surjective
#print axioms pencil_base_incidence_degree_obstruction
end
end LeanSuite.PPTSlot

