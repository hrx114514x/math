import Suite.GlueV12SeedEmbed

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section generic
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem submatrix_equiv_mulVec (e : J ≃ I) (X : Matrix I I ℂ) (v : I → ℂ) :
    (X.submatrix e e) *ᵥ (v ∘ e) = (X *ᵥ v) ∘ e := by
  ext j
  change (∑ k : J, X (e j) (e k) * v (e k)) = ∑ i : I, X (e j) i * v i
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem submatrix_equiv_range (e : J ≃ I) (X : Matrix I I ℂ) (v : I → ℂ)
    (h : v ∈ LinearMap.range X.mulVecLin) :
    v ∘ e ∈ LinearMap.range (X.submatrix e e).mulVecLin := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨w ∘ e,submatrix_equiv_mulVec e X w⟩

theorem submatrix_equiv_twice (e : J ≃ I) (X : Matrix I I ℂ) :
    (X.submatrix e e).submatrix e.symm e.symm = X := by
  ext i j; simp [Matrix.submatrix_apply]

theorem submatrix_equiv_psd (e : J ≃ I) (X : Matrix I I ℂ) :
    (X.submatrix e e).PosSemidef ↔ X.PosSemidef := Matrix.posSemidef_submatrix_equiv e

theorem pd_iff_rank_full_of_psd {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    X.PosDef ↔ X.rank = Fintype.card I := by
  constructor
  · intro h
    exact Matrix.rank_of_isUnit _ h.isUnit
  · intro h
    apply psd_posDef_of_no_kernel hX
    intro v hv
    have hR : Module.finrank ℂ (LinearMap.range X.mulVecLin) = Fintype.card I := by
      rw [Matrix.range_mulVecLin,← Matrix.rank_eq_finrank_span_cols]
      exact h
    have e := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    rw [hR,Module.finrank_pi] at e
    have hK : Module.finrank ℂ (LinearMap.ker X.mulVecLin) = 0 := by omega
    have h0 : LinearMap.ker X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hK
    have hh : v ∈ LinearMap.ker X.mulVecLin := hv
    rw [h0] at hh
    simpa using hh

end generic

section product
variable {J K J' K' : Type}
variable [Fintype J] [Fintype K] [Fintype J'] [Fintype K']
variable [DecidableEq J] [DecidableEq K] [DecidableEq J'] [DecidableEq K']

theorem localPT_submatrix_product (e : J' ≃ J) (f : K' ≃ K)
    (X : Matrix (J×K) (J×K) ℂ) :
    localPT (X.submatrix (e.prodCongr f) (e.prodCongr f)) =
      (localPT X).submatrix (e.prodCongr f) (e.prodCongr f) := rfl

theorem localExtreme_submatrix_product (e : J' ≃ J) (f : K' ≃ K)
    (X : Matrix (J×K) (J×K) ℂ) (h : localExtreme X) :
    localExtreme (X.submatrix (e.prodCongr f) (e.prodCongr f)) := by
  let t := e.prodCongr f
  intro U V hUV hU hV hTU hTV
  have d := congrArg (fun Z : Matrix (J'×K') (J'×K') ℂ => Z.submatrix t.symm t.symm) hUV
  change U.submatrix t.symm t.symm+V.submatrix t.symm t.symm =
    (X.submatrix t t).submatrix t.symm t.symm at d
  rw [submatrix_equiv_twice] at d
  have h1 : (localPT (U.submatrix t.symm t.symm)).PosSemidef :=
    hTU.submatrix (e.symm.prodCongr f.symm)
  have h2 : (localPT (V.submatrix t.symm t.symm)).PosSemidef :=
    hTV.submatrix (e.symm.prodCongr f.symm)
  obtain ⟨r,hr,eq⟩ := h _ _ d (hU.submatrix _) (hV.submatrix _) h1 h2
  have t' := congrArg (fun Z : Matrix (J×K) (J×K) ℂ => Z.submatrix t t) eq
  change (U.submatrix t.symm t.symm).submatrix t t = (r:ℂ) • X.submatrix t t at t'
  have ht : (U.submatrix t.symm t.symm).submatrix t t = U := submatrix_equiv_twice t.symm U
  rw [ht] at t'
  exact ⟨r,hr,t'⟩

theorem marginalL_reindex (e : J' ≃ J) (f : K' ≃ K) (X : Matrix (J×K) (J×K) ℂ) :
    marginalL (X.submatrix (e.prodCongr f) (e.prodCongr f)) = (marginalL X).submatrix e e := by
  ext a c
  change (∑ b : K', X (e a,f b) (e c,f b)) = ∑ b : K, X (e a,b) (e c,b)
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

theorem marginalR_reindex (e : J' ≃ J) (f : K' ≃ K) (X : Matrix (J×K) (J×K) ℂ) :
    marginalR (X.submatrix (e.prodCongr f) (e.prodCongr f)) = (marginalR X).submatrix f f := by
  ext b d
  change (∑ a : J', X (e a,f b) (e a,f d)) = ∑ a : J, X (a,f b) (a,f d)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem posDef_reindexed (e : J' ≃ J) {X : Matrix J J ℂ} (h : X.PosDef) :
    (X.submatrix e e).PosDef := by
  apply posDef_of_equiv_principal e.symm
  rwa [submatrix_equiv_twice]

#print axioms localExtreme_submatrix_product
end product
end LeanSuite.GlueV10
