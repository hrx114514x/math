import Suite.RankV10ProjectedKernelNoLoss

namespace PPTRank
open scoped InnerProductSpace Matrix Polynomial
set_option maxHeartbeats 2600000

/-- At an old crossed-Gram zero, the actual projected kernel and
quotient admit bases in which the two chart normal directions give
the verified cofactor coefficient basis. -/
theorem projected_actual_kernel_normal_cofactor_basis
    {A B E E' F : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (Q : E →ₗ[ℂ] F) (hF : Module.finrank ℂ F = Module.finrank ℂ B+1)
    (e : Basis (Fin 3) ℂ A)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hBi : LinearMap.ker (C (e 0)) ≠ ⊥)
    (hKeep : ∀ y, y ≠ 0 → C (e 0) y = 0 →
      Disjoint (LinearMap.ker Q) (LinearMap.range (productBilinearDifferential C (e 0) y))) :
    let T := Q.comp (C (e 0))
    let k := Module.finrank ℂ (LinearMap.ker T)
    let S (W : B →ₗ[ℂ] F) := (LinearMap.range T).mkQ.comp (W.comp (LinearMap.ker T).subtype)
    ∃ (b : Basis (Fin k) ℂ (LinearMap.ker T))
      (f : Basis (Fin (k+1)) ℂ (F ⧸ LinearMap.range T)),
      LinearIndependent ℂ (fun i j : Fin (k+1) =>
        (signedTallMaximalMinors (affinePolynomialPencil
          (LinearMap.toMatrix b f (S (Q.comp (C (e 2)))))
          (LinearMap.toMatrix b f (S (Q.comp (C (e 1)))))) j).coeff i) := by
  classical
  dsimp only
  let T := Q.comp (C (e 0))
  let K₀ := LinearMap.ker (C (e 0))
  let K := LinearMap.ker T
  let R := LinearMap.range T
  let k := Module.finrank ℂ K
  let k₀ := Module.finrank ℂ K₀
  let S (W : B →ₗ[ℂ] F) := R.mkQ.comp (W.comp K.subtype)
  let P := projectedComponentNormalPencil C Q (e 0)
  obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBi
  have hkEq : K = K₀ := projected_slice_retains_old_kernel C Q (e 0) w hw (hKeep w hw0 hw)
  have hkk : k₀ = k := by change Module.finrank ℂ K₀ = Module.finrank ℂ K; rw [hkEq]
  let iso := LinearEquiv.ofEq K₀ K hkEq.symm
  let ek : Fin k₀ ≃ Fin k := finCongr hkk
  let ef : Fin (k₀+1) ≃ Fin (k+1) := finCongr (congrArg (fun z => z+1) hkk)
  obtain ⟨b₀,f₀,hLI⟩ := projected_old_component_leading_pencil_has_cofactor_basis C Cp g Q hF e htwo hBi hKeep
  have hcoe (i : Fin k₀) : ((iso (b₀ i) : K) : B) = (b₀ i : B) := rfl
  let b₁ := b₀.map iso
  have hmat (a : A) :
      LinearMap.toMatrix b₁ f₀ (S (Q.comp (C a))) = LinearMap.toMatrix b₀ f₀ (P a) := by
    apply Matrix.ext
    intro i j
    simp only [LinearMap.toMatrix_apply,Basis.map_apply]
    exact congrArg (fun z : B => f₀.repr (R.mkQ (Q (C a z))) i) (hcoe j)
  have hLI₁ : LinearIndependent ℂ (fun i j : Fin (k₀+1) =>
      (signedTallMaximalMinors (affinePolynomialPencil
        (LinearMap.toMatrix b₁ f₀ (S (Q.comp (C (e 2)))))
        (LinearMap.toMatrix b₁ f₀ (S (Q.comp (C (e 1)))))) j).coeff i) := by
    rw [hmat,hmat]
    exact hLI
  have hex : ∃ (b : Basis (Fin k₀) ℂ K)
      (f : Basis (Fin (k₀+1)) ℂ (F ⧸ R)),
      LinearIndependent ℂ (fun i j : Fin (k₀+1) =>
        (signedTallMaximalMinors (affinePolynomialPencil
          (LinearMap.toMatrix b f (S (Q.comp (C (e 2)))))
          (LinearMap.toMatrix b f (S (Q.comp (C (e 1)))))) j).coeff i) :=
    ⟨b₁,f₀,hLI₁⟩
  rw [hkk] at hex
  exact hex

#print axioms projected_actual_kernel_normal_cofactor_basis
end PPTRank
