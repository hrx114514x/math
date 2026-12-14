import Suite.RankV10RankOneProduct
import Suite.RankV10PrimedAntilinear
import Suite.RankV10AbstractGramCone

open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
set_option maxHeartbeats 2200000

/-- An actual second-input slice of an extreme nonproduct PPT Gram system
has dimension at least two whenever it is nonzero. Rank one is ruled out
by an explicit product Gram row and cone subtraction, rather than an
assumed rank-one obstruction or an external rigidity citation. -/
theorem nonzero_second_slice_rank_ge_two_of_extreme_gram
    {A B F F' A₀ B₀ : Type*}
    [Fintype A₀] [Fintype B₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (aBasis : Basis A₀ ℂ A) (bBasis : Basis B₀ ℂ B)
    (M : Matrix (A₀ × B₀) (A₀ × B₀) ℂ)
    (hM : M = actualGramMatrix (fun p : A₀ × B₀ => C (aBasis p.1) (bBasis p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (nonproduct : ∀ (a : A₀ → ℂ) (b : B₀ → ℂ) (c : ℂ), M ≠ c • productRowGram a b)
    (b₀ : B) (hnz : ∃ a, C a b₀ ≠ 0) :
    2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b₀)) := by
  classical
  obtain ⟨conjSub,conjSMul⟩ := primed_sub_and_conj_smul_of_crossgram C Cp gram
  let T := C.flip b₀
  obtain ⟨a₀,ha₀⟩ := hnz
  let e := T a₀
  have he : e ≠ 0 := ha₀
  have hne : LinearMap.range T ≠ ⊥ := by
    intro h
    have he' : e ∈ LinearMap.range T := ⟨a₀,rfl⟩
    exact he (by simpa only [h,Submodule.mem_bot] using he')
  have hpos : 0 < Module.finrank ℂ (LinearMap.range T) :=
    Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.mp h)
  apply Classical.byContradiction
  intro h
  have hrank : Module.finrank ℂ (LinearMap.range T) = 1 := by
    change ¬ 2 ≤ Module.finrank ℂ (LinearMap.range T) at h
    omega
  let v₀ : LinearMap.range T := ⟨e,⟨a₀,rfl⟩⟩
  have hv₀ : v₀ ≠ 0 := fun hz => he (congrArg Subtype.val hz)
  have hv (a : A) : ∃ c : ℂ, c • e = T a := by
    have hh := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hrank
      (⟨T a,⟨a,rfl⟩⟩ : LinearMap.range T)
    obtain ⟨c,hc⟩ := hh
    exact ⟨c,congrArg Subtype.val hc⟩
  let lam : A →ₗ[ℂ] ℂ := (⟪e,e⟫_ℂ)⁻¹ • ((innerSL ℂ e).toLinearMap.comp T)
  have hnorm : ⟪e,e⟫_ℂ ≠ 0 := fun hz => he ((@inner_self_eq_zero ℂ _ _ _ _).mp hz)
  have hlam₀ : lam a₀ = 1 := by
    change (⟪e,e⟫_ℂ)⁻¹ * ⟪e,e⟫_ℂ = 1
    exact inv_mul_cancel₀ hnorm
  have hrow (a : A) : C a b₀ = lam a • C a₀ b₀ := by
    obtain ⟨c,hc⟩ := hv a
    have hl : lam a = c := by
      change (⟪e,e⟫_ℂ)⁻¹ * ⟪e,T a⟫_ℂ = c
      rw [← hc,inner_smul_right,mul_comm c, ←mul_assoc,inv_mul_cancel₀ hnorm,one_mul]
    change T a = lam a • e
    rw [hl,hc]
  obtain ⟨u,up,r,_,_,hr,rw0,rwp,res⟩ :=
    rank_one_second_slice_gives_matched_product_rows C Cp gram conjSub conjSMul a₀ b₀
      lam hlam₀ ha₀ hrow
  obtain ⟨i,hi⟩ : ∃ i, lam (aBasis i) ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have he : lam = 0 := aBasis.ext fun i => not_ne_iff.mp fun hi => hn ⟨i,hi⟩
    simp [he] at hlam₀
  let rf : B →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap.comp (C a₀)
  have hrf (b : B) : rf b = r b := by
    change ⟪u,C a₀ b⟫_ℂ = r b
    rw [rw0,hlam₀,one_mul]
  obtain ⟨j,hj⟩ : ∃ j, r (bBasis j) ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have he : rf = 0 := bBasis.ext fun j => by
      change rf (bBasis j) = 0
      rw [hrf]
      exact not_ne_iff.mp fun hj => hn ⟨j,hj⟩
    exact hr (by rw [← hrf,he,LinearMap.zero_apply])
  exact extreme_nonproduct_excludes_abstract_matched_rows
    (fun i j => C (aBasis i) (bBasis j)) (fun i j => Cp (aBasis i) (bBasis j))
    (fun x z y w => gram (aBasis x) (aBasis z) (bBasis y) (bBasis w))
    M hM extreme nonproduct u up (fun i => lam (aBasis i)) (fun j => r (bBasis j))
    (fun i j => rw0 (aBasis i) (bBasis j)) (fun i j => rwp (aBasis i) (bBasis j))
    ⟨i,j,mul_ne_zero hi hj⟩
    (fun x z y w => res (aBasis x) (aBasis z) (bBasis y) (bBasis w))

#print axioms nonzero_second_slice_rank_ge_two_of_extreme_gram
end PPTRank
