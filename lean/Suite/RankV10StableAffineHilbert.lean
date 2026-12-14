import Suite.RankV10GradedIdealTransition

namespace PPTRank
open MvPolynomial
set_option maxHeartbeats 2500000

private theorem dehom_scalar {σ : Type*} (c : ℂ) :
    dehomAtOne (C c : MvPolynomial (Option σ) ℂ) = C c := by simp [dehomAtOne]

private theorem dehom_homogenizing_var {σ : Type*} :
    dehomAtOne (X none : MvPolynomial (Option σ) ℂ) = 1 := by
  change (eval₂Hom C (Option.elim' 1 X)) (X none) = 1
  simp only [eval₂Hom_X']
  rfl

private theorem dehom_surj {σ : Type*} :
    Function.Surjective (dehomAtOne : MvPolynomial (Option σ) ℂ →+* MvPolynomial σ ℂ) := by
  intro p
  obtain ⟨q,_,h⟩ := explicit_high_degree_homogeneous_lift p p.totalDegree le_rfl
  exact ⟨q,h⟩

noncomputable def homogeneousIdealDehomMap {σ : Type*}
    (I : Ideal (MvPolynomial (Option σ) ℂ)) (d : ℕ) :
    ((homogeneousSubmodule (Option σ) ℂ d) ⧸ idealOnHomogeneousGrade I d) →ₗ[ℂ]
      (MvPolynomial σ ℂ ⧸ I.map dehomAtOne) :=
  (idealOnHomogeneousGrade I d).liftQ
    { toFun := fun p => Ideal.Quotient.mk _ (dehomAtOne p)
      map_add' := fun p q => by simp
      map_smul' := fun c p => by
        simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_C_mul, map_mul, dehom_scalar]
        rw [Algebra.smul_def] <;> rfl } (by
        intro p hp
        rw [LinearMap.mem_ker]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.mem_map_of_mem dehomAtOne hp)

private theorem homogeneous_dehom_transition {σ : Type*}
    (I : Ideal (MvPolynomial (Option σ) ℂ)) (d : ℕ)
    (x : (homogeneousSubmodule (Option σ) ℂ d) ⧸ idealOnHomogeneousGrade I d) :
    homogeneousIdealDehomMap I (d+1) (homogeneousIdealTransition none I d x) =
      homogeneousIdealDehomMap I d x := by
  obtain ⟨p,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Ideal.Quotient.mk (I.map dehomAtOne) (dehomAtOne (X none * (p : MvPolynomial (Option σ) ℂ))) = _
  rw [map_mul,dehom_homogenizing_var,one_mul]
  rfl

/-- Eventual homogeneous Hilbert dimension equals the affine
determinantal quotient dimension when the hyperplane at infinity
contains no projective zeros. No algebraic-geometry degree theorem
or module localization library is used. -/
theorem stable_homogeneous_hilbert_is_affine_finrank
    {σ : Type*} [Fintype σ]
    [∀ d : ℕ, FiniteDimensional ℂ (homogeneousSubmodule (Option σ) ℂ d)]
    (I : Ideal (MvPolynomial (Option σ) ℂ))
    (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (hInf : zeroLocus (I ⊔ Ideal.span {X none}) ⊆ ({0}:Set (Option σ → ℂ)))
    (D₀ c : ℕ)
    (hFin : ∀ d ≥ D₀, Module.finrank ℂ ((homogeneousSubmodule (Option σ) ℂ d) ⧸
      idealOnHomogeneousGrade I d) = c) :
    Module.finrank ℂ (MvPolynomial σ ℂ ⧸ I.map dehomAtOne) = c := by
  classical
  obtain ⟨D,hD,hInj⟩ := stable_homogeneous_ideal_transition_injective none I hI hInf D₀ c hFin
  obtain ⟨E,hE⟩ := origin_only_at_infinity_gives_high_grade_surjective_step none I hI hInf
  let M := max D E
  have hM : D₀ ≤ M := hD.trans (le_max_left ..)
  have hTinj (d : ℕ) : Function.Injective (homogeneousIdealTransition none I (M+d)) :=
    hInj _ (by dsimp [M]; omega)
  have hTsurj (d : ℕ) : Function.Surjective (homogeneousIdealTransition none I (M+d)) :=
    homogeneous_ideal_transition_surjective_of_grade_step none I _
      (hE _ (by dsimp [M]; omega))
  let F := homogeneousIdealDehomMap I (M+0)
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hAux (d : ℕ) (x : _ ⧸ idealOnHomogeneousGrade I (M+d)) :
        ∃ v, F v = homogeneousIdealDehomMap I (M+d) x := by
      induction d with
      | zero => exact ⟨x,rfl⟩
      | succ d ih =>
        obtain ⟨z,hz⟩ := hTsurj d x
        obtain ⟨v,hv⟩ := ih z
        exact ⟨v,hv.trans ((homogeneous_dehom_transition I (M+d) z).symm.trans
          (congrArg (homogeneousIdealDehomMap I (M+d+1)) hz))⟩
    obtain ⟨q,hq,he⟩ := explicit_high_degree_homogeneous_lift p (M+p.totalDegree) (by omega)
    obtain ⟨v,hv⟩ := hAux p.totalDegree (Submodule.Quotient.mk ⟨q,hq⟩)
    refine ⟨v,hv.trans ?_⟩
    exact congrArg (Ideal.Quotient.mk _) he
  have hFker : LinearMap.ker F = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    obtain ⟨p,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change Ideal.Quotient.mk (I.map dehomAtOne) (dehomAtOne p) = 0 at hy
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp hy
    obtain ⟨s,hs,hsp⟩ := (Ideal.mem_map_iff_of_surjective _ dehom_surj).mp hm
    let lift (d : ℕ) : homogeneousSubmodule (Option σ) ℂ (M+d) :=
      ⟨X none^d * (p : MvPolynomial (Option σ) ℂ),by
        have h := (isHomogeneous_X (R := ℂ) (none : Option σ)).pow d
        simpa [Nat.add_comm] using h.mul p.2⟩
    have liftEval (d : ℕ) : dehomAtOne (lift d : MvPolynomial (Option σ) ℂ) = dehomAtOne (p : MvPolynomial (Option σ) ℂ) := by
      change dehomAtOne (X none^d * (p : MvPolynomial (Option σ) ℂ)) = _
      rw [map_mul,map_pow,dehom_homogenizing_var,one_pow,one_mul]
    have liftStep (d : ℕ) : homogeneousIdealTransition none I (M+d)
        (Submodule.Quotient.mk (lift d)) = Submodule.Quotient.mk (lift (d+1)) := by
      change Submodule.Quotient.mk (homogeneousCoordinateTransition none _ (lift d)) = _
      congr 1
      apply Subtype.ext
      change X none * (X none^d * (p : MvPolynomial (Option σ) ℂ)) = X none^(d+1) * _
      rw [pow_succ',mul_assoc]
    have descend (d : ℕ) :
        Submodule.Quotient.mk (lift d) = (0 : _ ⧸ idealOnHomogeneousGrade I (M+d)) →
        Submodule.Quotient.mk p = (0 : _ ⧸ idealOnHomogeneousGrade I (M+0)) := by
      induction d with
      | zero =>
        have hz : lift 0 = p := Subtype.ext (by change X none^0 * _ = _; simp)
        rw [hz]; exact id
      | succ d ih =>
        intro hh
        apply ih
        apply hTinj d
        rw [liftStep,hh,map_zero]
    obtain ⟨r,hr,hrH,he⟩ := graded_ideal_element_homogenizes_within_ideal I hI s hs
      (M+s.totalDegree) (by omega)
    have hsame : (lift s.totalDegree : MvPolynomial (Option σ) ℂ) = r :=
      dehomAtOne_injective_on_fixed_homogeneous_degree _ _ _ (lift _).2 hrH
        ((liftEval _).trans (he.trans hsp).symm)
    apply descend s.totalDegree
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (lift s.totalDegree : MvPolynomial (Option σ) ℂ) ∈ I
    rwa [hsame]
  let e := LinearEquiv.ofBijective F ⟨LinearMap.ker_eq_bot.mp hFker,hFsurj⟩
  exact e.finrank_eq.symm.trans (hFin (M+0) (by omega))

#print axioms stable_homogeneous_hilbert_is_affine_finrank
end PPTRank
