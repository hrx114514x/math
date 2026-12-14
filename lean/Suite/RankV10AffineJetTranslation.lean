import Suite.RankV10AffineJetLength

namespace PPTRank
open MvPolynomial
set_option maxHeartbeats 1800000

/-- Translation is an automorphism of the affine coordinate ring. -/
noncomputable def affinePolynomialTranslation {σ : Type*} (x : σ → ℂ) :
    MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ :=
  let f (x : σ → ℂ) := MvPolynomial.aeval (fun i => X i + C (x i))
  have he (y : σ → ℂ) : (f (-y)).comp (f y) = AlgHom.id ℂ (MvPolynomial σ ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f,add_assoc]
  AlgEquiv.ofAlgHom (f x) (f (-x)) (by simpa using he (-x)) (he x)

theorem affine_translation_eval_at_origin {σ : Type*} (x : σ → ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval 0 (affinePolynomialTranslation x p) = MvPolynomial.eval x p := by
  have he : (MvPolynomial.eval 0).comp (affinePolynomialTranslation x).toRingHom = MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext <;> intro i <;>
      simp [affinePolynomialTranslation,RingHom.comp_apply]
  exact congrArg (fun r : MvPolynomial σ ℂ →+* ℂ => r p) he

theorem affine_translation_maps_point_ideal_to_origin {σ : Type*} (x : σ → ℂ) :
    (affineJetPointIdeal x).map (affinePolynomialTranslation x).toRingHom = affineJetPointIdeal 0 := by
  let f : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ := (affinePolynomialTranslation x).toRingHom
  have h : Function.Surjective f := (affinePolynomialTranslation x).surjective
  ext p
  obtain ⟨q,rfl⟩ := h p
  change f q ∈ (affineJetPointIdeal x).map f ↔ _
  rw [Ideal.mem_map_iff_of_surjective f h]
  constructor
  · rintro ⟨r,hr,he⟩
    have hq := (affinePolynomialTranslation x).injective he
    subst r
    change MvPolynomial.eval 0 (affinePolynomialTranslation x q) = 0
    rwa [affine_translation_eval_at_origin]
  · intro h'
    refine ⟨q,?_ ,rfl⟩
    change MvPolynomial.eval 0 (affinePolynomialTranslation x q) = 0 at h'
    rwa [affine_translation_eval_at_origin] at h'

/-- The exact affine Taylor-jet length is independent of the point,
not just of generic points or a fixed coordinate origin. -/
theorem affine_two_variable_jet_finrank (x : Fin 2 → ℂ) (k : ℕ) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ (affineJetPointIdeal x)^k) = (k+1).choose 2 := by
  let I := (affineJetPointIdeal x)^k
  let J := (affineJetPointIdeal (0:Fin 2 → ℂ))^k
  have h : J = I.map (affinePolynomialTranslation x).toRingHom := by
    simp only [I,J,Ideal.map_pow,affine_translation_maps_point_ideal_to_origin]
  let e : (MvPolynomial (Fin 2) ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ J) :=
    Ideal.quotientEquivAlg I J (affinePolynomialTranslation x) h
  exact e.toLinearEquiv.finrank_eq.trans (affine_origin_jet_finrank k)

#print axioms affine_two_variable_jet_finrank
end PPTRank
