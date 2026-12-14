import Suite.RankV10LiteralThreeByNBirank
import Suite.RankMatrixGram

namespace PPTRank
open scoped Matrix ComplexOrder BigOperators

/-- Canonical Gram family with its actual column span as target. -/
noncomputable def exactSpanFamily
    {I J : Type} [Fintype I] [Fintype J]
    (D : I × J → EuclideanSpace ℂ (I × J)) :
    (I → ℂ) →ₗ[ℂ] (J → ℂ) →ₗ[ℂ] Submodule.span ℂ (Set.range D) := by
  let L := Submodule.span ℂ (Set.range D)
  let F := contractLinear (fun i j => D (i,j))
  exact { toFun := fun x => (F x).codRestrict L fun y => by
            change (∑ ij : I × J, (x ij.1*y ij.2) • D ij) ∈ L
            exact L.sum_mem fun ij _ => L.smul_mem _ (Submodule.subset_span ⟨ij,rfl⟩)
          map_add' := fun x y => LinearMap.ext fun z => Subtype.ext (LinearMap.congr_fun (F.map_add x y) z)
          map_smul' := fun c x => LinearMap.ext fun z => Subtype.ext (LinearMap.congr_fun (F.map_smul c x) z) }

theorem exact_span_family_basis
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (D : I × J → EuclideanSpace ℂ (I × J)) (i : I) (j : J) :
    (exactSpanFamily D (Pi.basisFun ℂ I i) (Pi.basisFun ℂ J j) : EuclideanSpace ℂ (I × J)) = D (i,j) := by
  change (∑ p : I × J, ((Pi.basisFun ℂ I i) p.1*(Pi.basisFun ℂ J j) p.2) • D p) = D (i,j)
  rw [Finset.sum_eq_single (i,j)]
  · simp
  · rintro ⟨a,b⟩ _ h
    by_cases ha : i=a
    · have hb : j ≠ b := fun he => h (Prod.ext ha.symm he.symm)
      simp [Pi.basisFun_apply,Pi.single_apply,hb,Ne.symm hb]
    · simp [Pi.basisFun_apply,Pi.single_apply,ha,Ne.symm ha]
  · simp

theorem exact_span_family_basis_spans
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (D : I × J → EuclideanSpace ℂ (I × J)) :
    Submodule.span ℂ (Set.range (fun ij : I × J => exactSpanFamily D
      (Pi.basisFun ℂ I ij.1) (Pi.basisFun ℂ J ij.2))) = ⊤ := by
  let L := Submodule.span ℂ (Set.range D)
  let S := Submodule.span ℂ (Set.range (fun ij : I × J => exactSpanFamily D
      (Pi.basisFun ℂ I ij.1) (Pi.basisFun ℂ J ij.2)))
  show S = ⊤
  apply top_unique
  intro x _
  have hx : (x:EuclideanSpace ℂ (I × J)) ∈ Submodule.map L.subtype S := by
    have hle : L ≤ Submodule.map L.subtype S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      refine ⟨_,Submodule.subset_span ⟨(i,j),rfl⟩,?_⟩
      exact exact_span_family_basis D i j
    exact hle x.2
  obtain ⟨y,hy,hey⟩ := hx
  have hexy : y = x := Subtype.ext hey
  exact hexy ▸ hy

theorem exactSpanFamily_contract_kernel
    {I J : Type} [Fintype I] [Fintype J]
    (M D : Matrix (I × J) (I × J) ℂ) (hD : M = Dᴴ * D)
    (x : I → ℂ) (y : J → ℂ) (hxy : exactSpanFamily (euclideanColumn D) x y = 0) :
    M.mulVec (fun p : I × J => x p.1 * y p.2) = 0 := by
  classical
  have hp := congrArg (fun z : Submodule.span ℂ (Set.range (euclideanColumn D)) =>
        (z : EuclideanSpace ℂ (I × J))) hxy
  change (∑ p : I × J, (x p.1*y p.2) • euclideanColumn D p) = 0 at hp
  have hz : D.mulVec (fun p : I × J => x p.1 * y p.2) = 0 := by
    funext p
    let ev : EuclideanSpace ℂ (I × J) →ₗ[ℂ] ℂ :=
      {toFun := fun z => z p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
    have hp' := congrArg ev hp
    rw [map_zero,map_sum] at hp'
    have heval (q : I × J) : ev ((x q.1 * y q.2) • euclideanColumn D q) =
        (x q.1 * y q.2) * D p q := rfl
    simp only [heval] at hp'
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hp'
  rw [hD,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]

theorem exactSpanFamily_cross
    {I J : Type} [Fintype I] [Fintype J]
    (D Dp : I × J → EuclideanSpace ℂ (I × J))
    (g : CrossGram (fun i j => D (i,j)) (fun i j => Dp (i,j))) :
    CrossGram (fun a b => exactSpanFamily D a b) (fun a b => exactSpanFamily Dp (fun i => star (a i)) b) := by
  intro a c b d
  exact crossGram_contract g a c b d

theorem exactSpanFamily_actualGram
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M D : Matrix (I × J) (I × J) ℂ) (hD : M = Dᴴ * D) :
    M = actualGramMatrix (fun p : I × J =>
      exactSpanFamily (euclideanColumn D) (Pi.basisFun ℂ I p.1) (Pi.basisFun ℂ J p.2)) := by
  ext i j
  change M i j = inner (𝕜:=ℂ)
     (exactSpanFamily (euclideanColumn D) (Pi.basisFun ℂ I i.1) (Pi.basisFun ℂ J i.2) : EuclideanSpace ℂ (I × J))
     (exactSpanFamily (euclideanColumn D) (Pi.basisFun ℂ I j.1) (Pi.basisFun ℂ J j.2) : EuclideanSpace ℂ (I × J))
  rw [exact_span_family_basis,exact_span_family_basis,inner_euclideanColumn,← hD]

/-- Full local supports are expressed as the absence of unused product factors. -/
theorem ppt_matrix_product_free_three_by_n_has_equal_birank
    {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (M : Matrix (I × J) (I × J) ℂ)
    (hM : M.PosSemidef) (hP : (partialFirst M).PosSemidef)
    (hI : Fintype.card I = 3)
    (fullI : ∀ x : I → ℂ, (∀ y : J → ℂ, M.mulVec (fun p => x p.1 * y p.2) = 0) → x = 0)
    (fullJ : ∀ y : J → ℂ, (∀ x : I → ℂ, M.mulVec (fun p => x p.1 * y p.2) = 0) → y = 0)
    (hrank : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Fintype.card J + 1)
    (productFree : ∀ (x : I → ℂ) (y : J → ℂ),
      (fun p : I × J => x p.1*y p.2) ≠ 0 →
      (fun p : I × J => x p.1*y p.2) ∉ LinearMap.range M.mulVecLin) :
    Module.finrank ℂ (LinearMap.range (partialFirst M).mulVecLin) = Fintype.card J + 1 := by
  classical
  obtain ⟨D,Dp,hD,hDp,g⟩ := ppt_has_crossed_columns M hM hP
  let X := exactSpanFamily (euclideanColumn D)
  let Xp := exactSpanFamily (euclideanColumn Dp)
  let Y (x : I → ℂ) := Xp (fun i => star (x i))
  have gXY : CrossGram (fun a b => X a b) (fun a b => Y a b) :=
    exactSpanFamily_cross _ _ g
  let e := Pi.basisFun ℂ I
  let f := Pi.basisFun ℂ J
  have hX : ∀ x y, X x y = 0 → M.mulVec (fun p : I × J => x p.1 * y p.2) = 0 := by
    exact exactSpanFamily_contract_kernel M D hD
  have he : ∀ i, (fun j => star (e i j)) = e i := by
    intro i
    funext j
    simp only [e,Pi.basisFun_apply,Pi.single_apply]
    split <;> simp
  have hXM : M = actualGramMatrix (fun p : I × J => X (e p.1) (f p.2)) :=
    exactSpanFamily_actualGram M D hD
  have hI' : Module.finrank ℂ (I → ℂ) = 3 := by simpa using hI
  have hJ' : Module.finrank ℂ (J → ℂ) = Fintype.card J := by simp
  have hr : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Module.finrank ℂ (J → ℂ) + 1 :=
    hrank.trans (congrArg (fun t : ℕ => t+1) hJ'.symm)
  have hspanY : Submodule.span ℂ (Set.range (fun ij : I × J => Y (e ij.1) (f ij.2))) = ⊤ := by
    simpa only [Y,Xp,he] using exact_span_family_basis_spans (euclideanColumn Dp)
  have hA0 (x : I → ℂ) (H : ∀ y, X x y = 0) : x = 0 := fullI x fun y => hX x y (H y)
  have hB0 (y : J → ℂ) (H : ∀ x, X x y = 0) : y = 0 := fullJ y fun x => hX x y (H x)
  have hsX := exact_span_family_basis_spans (euclideanColumn D)
  let T := Submodule.span ℂ (Set.range (euclideanColumn D))
  let Tp := Submodule.span ℂ (Set.range (euclideanColumn Dp))
  have H := @literal_three_by_n_product_free_birank (I → ℂ) (J → ℂ) T Tp I J
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    X Y gXY hI' hA0 hB0 e f hsX hspanY M hXM hr productFree
  exact H.trans (congrArg (fun t : ℕ => t+1) hJ')

#print axioms exact_span_family_basis
#print axioms exact_span_family_basis_spans
#print axioms exactSpanFamily_contract_kernel
#print axioms exactSpanFamily_cross
#print axioms exactSpanFamily_actualGram
#print axioms ppt_matrix_product_free_three_by_n_has_equal_birank
end PPTRank
