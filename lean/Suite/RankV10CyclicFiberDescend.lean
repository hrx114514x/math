import Suite.RankV10CyclicFiberAlternating

namespace PPTRank
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]

theorem alternating_symmetric_signed (F : V→ₗ[ℂ]V→ₗ[ℂ]ℂ)
    (alt : ∀ u,F u u=0) (u v : V) : F u v= -F v u := by
  have Z := alt (u+v)
  simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at Z
  linear_combination Z

/-- Algebraic descent of the genuinely alternating first
differentiated identity. The right inverse of the regular slice
does not introduce any condition on its kernel. -/
theorem cyclic_fiber_alternating_descends (L : V→ₗ[ℂ]E)
    (surj : Function.Surjective L) (F : V→ₗ[ℂ]V→ₗ[ℂ]ℂ)
    (D : V→ₗ[ℂ]E→ₗ[ℂ]ℂ) (alt : ∀ v,F v v=0)
    (first : ∀ h v,F h v=D h (L v)) :
    ∃ O : E→ₗ[ℂ]E→ₗ[ℂ]ℂ,
      (∀ z,O z z=0) ∧ (∀ h v,F h v=O (L h) (L v)) := by
  obtain ⟨S,eq⟩:=L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have right (v : E) : L (S v)=v :=
    congrArg (fun M : E→ₗ[ℂ]E=>M v) eq
  let O : E→ₗ[ℂ]E→ₗ[ℂ]ℂ :=
    { toFun := fun z=>(F (S z)).comp S
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        simp
      map_smul' := by
        intro a u
        apply LinearMap.ext
        intro z
        simp }
  refine ⟨O,fun z=>alt (S z),?_⟩
  intro h v
  change F h v=F (S (L h)) (S (L v))
  calc
    _= -F v h := alternating_symmetric_signed F alt _ _
    _= -D v (L h) := by rw [←first]
    _= -F v (S (L h)) := by rw [first,right]
    _= F (S (L h)) v := (alternating_symmetric_signed F alt _ _).symm
    _= F (S (L h)) (S (L v)) := by rw [first,first,right]

/-- The second differentiated kernel-section relation gives balance
on each actual generator. In combination with cyclicity this forces
the full residual bilinear form to vanish. The two differential
identities remain explicit premises of this algebraic endpoint. -/
theorem cyclic_fiber_first_second_identities_force_factor
    (L : V→ₗ[ℂ]E) (ls : Function.Surjective L)
    (F : V→ₗ[ℂ]V→ₗ[ℂ]ℂ) (D : V→ₗ[ℂ]E→ₗ[ℂ]ℂ) (alt : ∀ v,F v v=0)
    (first : ∀ h v,F h v=D h (L v))
    (G : Set (Module.End ℂ E))
    (comm : ∀ P∈G,∀ T∈G,Commute P T)
    (second : ∀ P∈G,∀ h,∃ s : V,L s=P (L h) ∧ ∀ v,F s v=D h (P (L v)))
    (x₀ : E)
    (cyclic : Submodule.span ℂ ((fun T : Module.End ℂ E=>T x₀) '' (Algebra.adjoin ℂ G : Set _))=⊤) :
    F=0 := by
  obtain ⟨O,Oa,factor⟩:=cyclic_fiber_alternating_descends L ls F D alt first
  have B (P : Module.End ℂ E) (hp : P∈G) (u w : E) : O (P u) w=O u (P w) := by
    obtain ⟨h,rfl⟩:=ls u
    obtain ⟨v,rfl⟩:=ls w
    obtain ⟨s,sv,fv⟩:=second P hp h
    obtain ⟨v',V'⟩:=ls (P (L v))
    calc
      _=F s v := by rw [factor,sv]
      _=D h (P (L v)) := fv v
      _=F h v' := by rw [first,V']
      _=O (L h) (P (L v)) := by rw [factor,V']
  have Z := cyclic_balanced_alternating_vanish G comm O B Oa x₀ cyclic
  ext h v : 2
  simp [factor,Z]

#print axioms cyclic_fiber_first_second_identities_force_factor
end
end PPTRank
