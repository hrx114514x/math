import Suite.RankV10ActualPureSecondPeelRecord
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2000000

/-- Actual retained second submodule and coordinates of the removed
pure lines. The zero directions are implicit in the Gram-identity
defect, so they never accidentally count as external pure classes. -/
structure ActualPureSecondPeeling
    {A B E : Type}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) where
  retained : Submodule ℂ B
  project : B→ₗ[ℂ] retained
  project_id : ∀ b : retained, project b=b
  index : Type
  [indexFintype : Fintype index]
  [indexDecidableEq : DecidableEq index]
  column : index→B
  coord : index→B→ₗ[ℂ] ℂ
  func : index→A→ₗ[ℂ] ℂ
  gram : index→E
  coord_column : ∀ i j,coord i (column j)=if i=j then 1 else 0
  coord_retained : ∀ i (b : retained),coord i b=0
  project_column : ∀ i,project (column i)=0
  func_ne_zero : ∀ i,func i≠0
  unit_gram : ∀ i,‖gram i‖=1
  gram_orthogonal : ∀ i j,i≠j→⟪gram i,gram j⟫_ℂ=0
  retained_orthogonal : ∀ i a (b : retained),⟪gram i,C a b⟫_ℂ=0
  actual_pure : ∀ a i,C a (column i)=func i a • gram i
  actual_expansion : ∀ a b,C a b=C a (project b)+∑ i,coord i b • C a (column i)
  retained_large : ∀ b : retained,b≠0 →
    2≤Module.finrank ℂ (LinearMap.range (C.flip b))
  preserve : ∀ U : Submodule ℂ A,surplus ((LinearMap.domRestrict' retained).comp C) U=surplus C U

attribute [instance] ActualPureSecondPeeling.indexFintype ActualPureSecondPeeling.indexDecidableEq

/-- Terminating case with no removable second direction. -/
theorem actual_pure_second_peeling_trivial
    {A B E : Type}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (large : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b))) :
    Nonempty (ActualPureSecondPeeling C) := by
  classical
  let e : (⊤ : Submodule ℂ B)≃ₗ[ℂ] B := Submodule.topEquiv
  exact ⟨{
    retained := ⊤
    project := e.symm.toLinearMap
    project_id := fun b => e.symm_apply_apply b
    index := Empty
    column := Empty.elim
    coord := Empty.elim
    func := Empty.elim
    gram := Empty.elim
    coord_column := fun i => nomatch i
    coord_retained := fun i => nomatch i
    project_column := fun i => nomatch i
    func_ne_zero := fun i => nomatch i
    unit_gram := fun i => nomatch i
    gram_orthogonal := fun i => nomatch i
    retained_orthogonal := fun i => nomatch i
    actual_pure := fun _ i => nomatch i
    actual_expansion := fun a b => by
      simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      change C a b=C a (e (e.symm b))
      rw [e.apply_symm_apply]
    retained_large := fun b hb => large b (fun H => hb (Subtype.ext H))
    preserve := fun U => (actual_surplus_unchanged_under_second_linear_equiv C _ e (fun _ _ => rfl) U).symm
  }⟩

/-- Lift any actual peel of a second submodule into the original
second space; optionally retain one normalized pure removed line. -/
theorem actual_pure_second_peeling_lift_extra
    {A B E X : Type}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype X] [DecidableEq X]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (R : Submodule ℂ B)
    (F : A→ₗ[ℂ] R→ₗ[ℂ] E) (hF : ∀ a (b : R),F a b=C a b)
    (q : B→ₗ[ℂ] R) (hq : ∀ b : R,q b=b)
    (p : X→B) (r : X→B→ₗ[ℂ] ℂ) (l : X→A→ₗ[ℂ] ℂ) (v : X→E)
    (pure : ∀ a i,C a (p i)=l i a • v i) (hne : ∀ i,l i≠0)
    (unit : ∀ i,‖v i‖=1) (orth : ∀ i j,i≠j→⟪v i,v j⟫_ℂ=0)
    (ro : ∀ i a (b : R),⟪v i,C a b⟫_ℂ=0)
    (rp : ∀ i j,r i (p j)=if i=j then 1 else 0)
    (rR : ∀ i (b : R),r i b=0)
    (qp : ∀ i,q (p i)=0)
    (expand : ∀ a b,C a b=C a (q b)+∑ i,r i b • C a (p i))
    (pres : ∀ U : Submodule ℂ A,surplus F U=surplus C U)
    (D : ActualPureSecondPeeling F) :
    Nonempty (ActualPureSecondPeeling C) := by
  classical
  let T := D.retained.map R.subtype
  let e : D.retained≃ₗ[ℂ] T := Submodule.equivMapOfInjective R.subtype R.subtype_injective D.retained
  let P : B→ₗ[ℂ] T := e.toLinearMap.comp (D.project.comp q)
  let pt : X⊕D.index→B := Sum.elim p (fun i => D.column i)
  let rt : X⊕D.index→B→ₗ[ℂ] ℂ := Sum.elim r (fun i => (D.coord i).comp q)
  let lt : X⊕D.index→A→ₗ[ℂ] ℂ := Sum.elim l D.func
  let vt : X⊕D.index→E := Sum.elim v D.gram
  have pe (b : B) : (P b:B)=(D.project (q b):R) := rfl
  have ce (b : D.retained) : (e b:B)=(b:R) := rfl
  refine ⟨{
    retained := T
    project := P
    index := X⊕D.index
    column := pt
    coord := rt
    func := lt
    gram := vt
    project_id := ?_
    coord_column := ?_
    coord_retained := ?_
    project_column := ?_
    func_ne_zero := ?_
    unit_gram := ?_
    gram_orthogonal := ?_
    retained_orthogonal := ?_
    actual_pure := ?_
    actual_expansion := ?_
    retained_large := ?_
    preserve := ?_
  }⟩
  · intro t
    obtain ⟨b,rfl⟩ := e.surjective t
    change e (D.project (q (e b)))=e b
    rw [ce,hq,D.project_id]
  · intro i j
    cases i <;> cases j
    · simpa [rt,pt] using rp _ _
    · simpa [rt,pt] using rR _ (D.column _)
    · simp [rt,pt,qp]
    · simpa [rt,pt,hq] using D.coord_column _ _
  · intro i b
    obtain ⟨t,rfl⟩ := e.surjective b
    cases i with
    | inl i => exact rR i (t:R)
    | inr j =>
      change D.coord j (q (e t))=0
      rw [ce,hq]
      exact D.coord_retained j t
  · intro i
    cases i
    · simp [P,pt,qp]
    · simp [P,pt,hq,D.project_column]
  · intro i
    cases i
    · exact hne _
    · exact D.func_ne_zero _
  · intro i
    cases i
    · exact unit _
    · exact D.unit_gram _
  · intro i j hij
    cases i <;> cases j
    · exact orth _ _ (fun H => hij (congrArg Sum.inl H))
    · -- A retained old pure unit lies in the Gram span of its pure first values.
      rename_i i j
      obtain ⟨a,ha⟩ : ∃ a,D.func j a≠0 := by
        by_contra! H
        apply D.func_ne_zero j
        ext a
        exact H a
      have H := ro i a (D.column j)
      rw [←hF,D.actual_pure,inner_smul_right] at H
      exact (mul_eq_zero.mp H).resolve_left ha
    · rename_i i j
      obtain ⟨a,ha⟩ : ∃ a,D.func i a≠0 := by
        by_contra! H
        apply D.func_ne_zero i
        ext a
        exact H a
      have H := ro j a (D.column i)
      rw [←hF,D.actual_pure,inner_smul_right] at H
      change ⟪D.gram i,v j⟫_ℂ=0
      rw [←inner_conj_symm,(mul_eq_zero.mp H).resolve_left ha,map_zero]
    · exact D.gram_orthogonal _ _ (fun H => hij (congrArg Sum.inr H))
  · intro i a b
    obtain ⟨t,rfl⟩ := e.surjective b
    cases i
    · exact ro _ a t
    · rw [ce,←hF]
      exact D.retained_orthogonal _ a t
  · intro a i
    cases i
    · exact pure _ _
    · rw [show C a (pt (Sum.inr _))=F a (D.column _) from (hF _ _).symm]
      exact D.actual_pure _ _
  · intro a b
    rw [Fintype.sum_sum_type]
    change C a b=C a (P b)+((∑ i,r i b • C a (p i))+
      ∑ j,D.coord j (q b) • C a (D.column j))
    rw [expand a b,pe]
    simp_rw [←hF]
    rw [D.actual_expansion]
    abel
  · intro t ht
    obtain ⟨b,rfl⟩ := e.surjective t
    have hb : b≠0 := fun H => ht (by rw [H,map_zero])
    have hG : C.flip (e b)=F.flip (b:R) := by ext a; exact (hF _ _).symm
    rw [hG]
    exact D.retained_large b hb
  · intro U
    let G := (LinearMap.domRestrict' T).comp C
    let XX := (LinearMap.domRestrict' D.retained).comp F
    have H (a : A) (b : D.retained) : G a (e b)=XX a b := (hF a b).symm
    exact (actual_surplus_unchanged_under_second_linear_equiv G XX e H U).trans
      ((D.preserve U).trans (pres U))

#print axioms actual_pure_second_peeling_trivial
#print axioms actual_pure_second_peeling_lift_extra
end PPTRank
