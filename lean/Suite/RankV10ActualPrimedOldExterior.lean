import Suite.RankV10ActualFiberEqNormal
import Suite.RankV10ActualOldZeroFiberCrossProjectionRank
import Suite.RankV10ActualExteriorTightOldNormalsSpan
import Suite.RankV10ReverseCrossedRank
namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 4700000
/-- At the actual paired rank n+1, the primed old normal spaces are
the literal orthogonal complements, and their exterior-square
partition spans the entire primed output. -/
theorem actual_primed_old_normals_equal_normal_cover_and_exterior
    {A B E E' J : Type*} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (hA : Module.finrank ℂ A=3) (e : Basis (Fin 3) ℂ A) (hn : 0<Module.finrank ℂ B)
    (hEp : Module.finrank ℂ E'=Module.finrank ℂ B+1)
    (htwo : ∀ b : B,b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : J→A) (hx : ∀ i,x i≠0) (hx' : ∀ i j, i≠j → x j∉Submodule.span ℂ {x i})
    (hK : ∀ j, LinearMap.ker (C (x j))≠⊥)
    (hCount : (∑ j,(Module.finrank ℂ (LinearMap.ker (C (x j)))+1).choose 2)=
      (Module.finrank ℂ B+1).choose 2) :
    let Lp (j : J) := Submodule.span ℂ {z | ∃ a b, b∈LinearMap.ker (C (x j)) ∧ z=Cp a b}
    (∀ j,Lp j=(LinearMap.range (Cp (x j)))ᗮ) ∧ (⨆ j,Lp j)=⊤ ∧
      (∀ j,Module.finrank ℂ (Lp j)=Module.finrank ℂ (LinearMap.ker (C (x j)))+1) ∧
      (∀ i j, i≠j → Module.finrank ℂ (LinearMap.range
        ((Lp j).orthogonalProjection.toLinearMap.comp (Lp i).subtype))≤1) ∧
      (∑ j,(Module.finrank ℂ (Lp j)).choose 2)=(Module.finrank ℂ E').choose 2 := by
  classical
  dsimp only
  let R := e.equivFun
  let cc (a : A) : A := R.symm (fun i => star (R a i))
  have ce (a : A) (i : Fin 3) : R (cc a) i = star (R a i) :=
    congrFun (R.apply_symm_apply _) i
  have cadd (a z : A) : cc (a+z) = cc a + cc z := by
    apply R.injective
    funext i
    simp only [map_add,Pi.add_apply,ce,star_add]
  have csmul (t : ℂ) (a : A) : cc (t • a) = star t • cc a := by
    apply R.injective
    funext i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,ce,star_mul,mul_comm]
  have ccc (a : A) : cc (cc a) = a := by
    apply R.injective
    funext i
    simp only [ce, star_star]

  have cc0 : cc 0=0 := by simpa only [zero_smul,star_zero] using csmul 0 (0:A)
  let D : A →ₗ[ℂ] B→ₗ[ℂ] E' := {
    toFun := fun a => Cp (cc a)
    map_add' := fun a b => by rw [cadd,map_add]
    map_smul' := fun t a => by rw [csmul,map_smulₛₗ,starRingEnd_apply,star_star]; rfl }
  have gd : CrossGram (fun a b => D a b) (fun a b => C (cc a) b) := by
    intro a z b w
    exact (g (cc z) (cc a) b w).symm
  have hrank (b : B) : Module.finrank ℂ (LinearMap.range (D.flip b))=
      Module.finrank ℂ (LinearMap.range (C.flip b)) := by
    let K := LinearMap.ker (D.flip b)
    let K' := LinearMap.ker (C.flip b)
    have hk (a : A) : a ∈ K ↔ cc a ∈ K' := (paired_zeros g (cc a) b).symm
    let F : K ≃+ K' := {
      toFun := fun a => ⟨cc a,(hk a).mp a.2⟩
      invFun := fun a => ⟨cc a,(hk (cc a)).mpr (by rw [ccc]; exact a.2)⟩
      left_inv := fun a => Subtype.ext (ccc a)
      right_inv := fun a => Subtype.ext (ccc a)
      map_add' := fun a c => Subtype.ext (cadd a c)
    }
    have ht : Function.Bijective (star : ℂ → ℂ) := star_involutive.bijective
    have he : Module.rank ℂ K = Module.rank ℂ K' :=
      rank_eq_of_equiv_equiv (star : ℂ → ℂ) F ht (fun r a => Subtype.ext (csmul r a))
    have hf : Module.finrank ℂ K = Module.finrank ℂ K' :=
      congrArg Cardinal.toNat he
    have hD := (D.flip b).finrank_range_add_finrank_ker
    have hC := (C.flip b).finrank_range_add_finrank_ker
    change Module.finrank ℂ (LinearMap.range (D.flip b)) + Module.finrank ℂ K = _ at hD
    change Module.finrank ℂ (LinearMap.range (C.flip b)) + Module.finrank ℂ K' = _ at hC
    omega

  have htwo' b hb := hrank b ▸ htwo b hb
  let y (j : J) := cc (x j)
  have hd (j : J) : D (y j)=Cp (x j) := by change Cp (cc (cc (x j)))=_; rw [ccc]
  have hy (j : J) : y j≠0 := fun H => hx j (by rw [←ccc (x j),show cc (x j)=0 from H,cc0])
  have hy' (i j : J) (hij : i≠j) : y j∉Submodule.span ℂ {y i} := by
    intro H
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp H
    apply hx' i j hij
    refine Submodule.mem_span_singleton.mpr ⟨star t,?_⟩
    have G := congrArg cc ht
    dsimp only [y] at G
    rwa [csmul,ccc,ccc] at G
  have hker (j : J) : LinearMap.ker (D (y j))=LinearMap.ker (C (x j)) := by
    rw [hd]
    ext b
    exact (paired_zeros g (x j) b).symm
  let L (j : J) := gramSpan D ⊤ (LinearMap.ker (D (y j)))
  let Lp (j : J) := Submodule.span ℂ {z | ∃ a b, b∈LinearMap.ker (C (x j)) ∧ z=Cp a b}
  have hL (j : J) : L j=Lp j := by
    unfold L Lp gramSpan
    rw [hker]
    congr 1
    ext v
    constructor
    · rintro ⟨a,_,b,hb,rfl⟩; exact ⟨cc a,b,hb,rfl⟩
    · rintro ⟨a,b,hb,rfl⟩
      exact ⟨cc a,Submodule.mem_top,b,hb,by change Cp (cc (cc a)) b=Cp a b; rw [ccc]⟩
  have hNormal (j : J) := actual_three_by_n_old_fiber_eq_normal D (fun a b => C (cc a) b) gd hA hEp htwo'
    (y j) (hy j) (by rw [hker]; exact hK j)
  have hDim (j : J) : Module.finrank ℂ (L j)=Module.finrank ℂ (LinearMap.ker (C (x j)))+1 := by
    obtain ⟨e',he'⟩ := actual_old_label_extends_to_first_basis_coordinate hA (y j) (hy j)
    have H := three_by_n_zero_component_image_dimension D (fun a b => C (cc a) b) gd e' hEp htwo'
      (by rw [he',hker]; exact hK j)
    change Module.finrank ℂ (gramSpan D ⊤ (LinearMap.ker (D (y j))))= _
    rw [he',hker j] at H
    rw [hker j]
    exact H
  have hCross (i j : J) (hij : i≠j) : Module.finrank ℂ (LinearMap.range
    ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1 := by
    obtain ⟨e',he'⟩ := actual_old_label_extends_to_first_basis_coordinate hA (y j) (hy j)
    have H := actual_old_zero_fiber_cross_projection_rank_le_one D (fun a b => C (cc a) b) gd e' hEp htwo'
      (by rw [he',hker]; exact hK j) (y i) (by rw [he']; exact hy' j i hij.symm)
    dsimp only at H
    rwa [he'] at H
  have hCount' : (∑ j,(Module.finrank ℂ (L j)).choose 2)=(Module.finrank ℂ E').choose 2 := by
    simpa only [hDim,hEp] using hCount
  constructor
  · intro j
    change Lp j=_
    rw [←hL j]
    change gramSpan D ⊤ (LinearMap.ker (D (y j)))=_
    rw [hNormal j,hd]
  · change (⨆ j,Lp j)=⊤ ∧ _
    have hc : (⨆ j,L j)=⊤ := actual_exterior_tight_old_normals_span_output L hCross hCount' (by rw [hEp]; omega)
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [hL] using hc
    · intro j
      change Module.finrank ℂ (Lp j)=_
      rw [←hL]
      exact hDim j
    · intro i j hij
      change Module.finrank ℂ (LinearMap.range ((Lp j).orthogonalProjection.toLinearMap.comp (Lp i).subtype))≤1
      rw [←hL i,←hL j]
      exact hCross i j hij
    · change (∑ j,(Module.finrank ℂ (Lp j)).choose 2)=_
      exact (Finset.sum_congr rfl (fun j _ => congrArg
        (fun Z : Submodule ℂ E' => (Module.finrank ℂ Z).choose 2) (hL j).symm)).trans hCount'
#print axioms actual_primed_old_normals_equal_normal_cover_and_exterior
end PPTRank
