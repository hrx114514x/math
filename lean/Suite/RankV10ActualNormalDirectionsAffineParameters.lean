import Suite.RankV10CommonAffineGraphCoordinateSystem
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 3000000
/-- Adapt a genuine three-dimensional basis to a prescribed old
nonzero first label. -/
theorem actual_old_label_extends_to_first_basis_coordinate
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (hA : Module.finrank ℂ A=3) (x : A) (hx : x≠0) :
    ∃ e : Basis (Fin 3) ℂ A, e 0=x := by
  classical
  have hX : LinearIndepOn ℂ id ({x}:Set A) :=
    (linearIndepOn_singleton_iff ℂ).mpr hx
  let S := hX.extend (Set.subset_univ _)
  let b : Basis S ℂ A := Basis.extend hX
  letI : Finite S := b.linearIndependent.finite
  letI : Fintype S := Fintype.ofFinite S
  have H : Fintype.card S=3 := (Module.finrank_eq_card_basis b).symm.trans hA
  let f := Fintype.equivFinOfCardEq H
  let x' : S := ⟨x,hX.subset_extend (Set.subset_univ _) (by simp)⟩
  let j := f x'
  let e := b.reindex (f.trans (Equiv.swap j 0))
  refine ⟨e,?_⟩
  dsimp only [e]
  rw [Basis.reindex_apply]
  have he : (f.trans (Equiv.swap j 0)).symm 0=x' := by
    apply (f.trans (Equiv.swap j 0)).injective
    simp [j]
  rw [he]
  change (Basis.extend hX) x'=x
  rw [Basis.coe_extend]
#print axioms actual_old_label_extends_to_first_basis_coordinate

/-- Finite normal directions in a quotient by the fixed first line
all admit one finite affine parameter, after a single shear. -/
theorem finite_old_normal_directions_have_shared_affine_parameter
    {A J : Type*} [AddCommGroup A] [Module ℂ A] [Fintype J]
    (e : Basis (Fin 3) ℂ A) (x : J → A)
    (h : ∀ j, x j∉Submodule.span ℂ {e 0}) :
    ∃ s : ℂ, ∃ u v : J → ℂ, (∀ j, u j≠0) ∧
      (∀ j, x j=(e.repr (x j) 0) • e 0 + u j • (e 1+(v j) • (e 2+s • e 1))) := by
  classical
  let X (j : J) := e.repr (x j) 1
  let Y (j : J) := e.repr (x j) 2
  have hXY (j : J) : X j=0 → Y j≠0 := by
    intro hx hy
    apply h j
    refine Submodule.mem_span_singleton.mpr ⟨e.repr (x j) 0,?_⟩
    have H := e.sum_repr (x j)
    simpa [Fin.sum_univ_three,X,Y,hx,hy] using H
  let T := Finset.univ.image (fun j => X j / Y j)
  obtain ⟨s,hs⟩ := T.finite_toSet.exists_not_mem
  let u (j : J) := X j-s*Y j
  let v (j : J) := Y j/(u j)
  have hn (j : J) : u j≠0 := by
    intro H
    have hxy := sub_eq_zero.mp H
    by_cases hY : Y j=0
    · rw [hY,mul_zero] at hxy
      exact hXY j hxy hY
    · have R : X j/Y j=s := (div_eq_iff hY).mpr hxy
      exact hs (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,R⟩)
  refine ⟨s,u,v,hn,fun j => ?_⟩
  have H := e.sum_repr (x j)
  rw [Fin.sum_univ_three] at H
  refine H.symm.trans ?_
  change (e.repr (x j) 0) • e 0+X j • e 1+Y j • e 2=
    (e.repr (x j) 0) • e 0+u j • (e 1+v j • (e 2+s • e 1))
  simp only [smul_add,smul_smul]
  have hh : u j*v j=Y j := by dsimp [v]; rw [mul_div_cancel₀ _ (hn j)]
  rw [←mul_assoc (u j) (v j) s,hh]
  have hh' : X j=u j+Y j*s := by dsimp [u]; ring
  rw [hh',add_smul]
  abel
#print axioms finite_old_normal_directions_have_shared_affine_parameter
end PPTRank

