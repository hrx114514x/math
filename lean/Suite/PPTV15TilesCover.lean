import Suite.PPTV15TilesNormalize
import Suite.PPTV15RationalKernelBasis
import Suite.PPTV15RationalIntersection

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open PPTTiles
noncomputable section

def tilesSideCol (b : Bool) (k : K) : Matrix I Unit ℚ := fun i _ => side b k i

theorem tilesSide_some_coord (b : Bool) (k : K) :
    ∃ i : I, side b k i≠0 := by
  exact (show ∀ b k, ∃ i : I, side b k i≠0 from by native_decide) b k

theorem tilesSideCol_inj (b : Bool) (k : K) :
    Function.Injective fun v : Unit→ℚ => tilesSideCol b k*ᵥ v := by
  intro x y h
  obtain ⟨i,hi⟩ := tilesSide_some_coord b k
  have e := congrFun h i
  change (∑ j : Unit,side b k i*x j)=(∑ j : Unit,side b k i*y j) at e
  simp only [Fintype.sum_unique] at e
  ext j
  cases j
  exact mul_left_cancel₀ hi e

def tilesSideP (b : Bool) (k : K) : Matrix I I ℂ :=
  cplxRat (rationalGramProj (tilesSideCol b k))

def tilesLeftLine (k : K) : Submodule ℂ (I→ℂ) :=
  Submodule.span ℂ ({fun i => cq (left k i)} : Set (I→ℂ))

theorem tilesSideP_hermitian (b : Bool) (k : K) : (tilesSideP b k).IsHermitian :=
  (rational_basis_projection_complex (tilesSideCol b k) (tilesSideCol_inj b k)).1

theorem tilesSideP_idempotent (b : Bool) (k : K) : tilesSideP b k*tilesSideP b k=tilesSideP b k :=
  (rational_basis_projection_complex (tilesSideCol b k) (tilesSideCol_inj b k)).2

theorem tilesSideP_kernel (b : Bool) (k : K) (v : I→ℂ) :
    tilesSideP b k*ᵥv=0 ↔ lin b k v=0 := by
  change cplxRat (rationalGramProj (tilesSideCol b k))*ᵥv=0 ↔ _
  rw [rationalGramProj_complex_kernel (tilesSideCol b k) (tilesSideCol_inj b k)]
  constructor
  · intro h
    have e := congrFun h ()
    simpa [Matrix.mulVec,dotProduct,rational_cols_conjTranspose,cplxRatBasis,tilesSideCol,lin,cq,
      Matrix.transpose_apply] using e
  · intro h
    ext j
    cases j
    simpa [Matrix.mulVec,dotProduct,rational_cols_conjTranspose,cplxRatBasis,tilesSideCol,lin,cq,
      Matrix.transpose_apply] using h

theorem tilesLeftLine_rational (k : K) : RationalColumnSpan (tilesLeftLine k) := by
  refine ⟨1,(fun i (_ : Fin 1) => left k i),fun v => ?_⟩
  rw [tilesLeftLine,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨fun _ => c,?_⟩
    ext i
    simp [Matrix.mulVec,dotProduct,cplxRatBasis,cq,mul_comm]
  · rintro ⟨c,rfl⟩
    refine ⟨c 0,?_⟩
    ext i
    simp [Matrix.mulVec,dotProduct,cplxRatBasis,cq,mul_comm]

/-- Actual seed covering list for arbitrary nonzero complex Bob
vectors. Three active marked Bob projections force the corresponding
three actual Alice lines to span the entire 3-dimensional space. -/
theorem tiles_seed_cover (α : I→ℂ) (y : I→ℂ) (hy : y≠0) :
    α ∈ ⨆ k, ⨆ (_ : tilesSideP false k*ᵥy≠0), tilesLeftLine k := by
  classical
  let mask : K→Bool := fun k => decide (lin false k y=0)
  obtain ⟨b,i,j,k,hij,hik,hjk,bi,bj,bk⟩ := three_same mask
  have hb : b=false := by
    cases b
    · rfl
    · exfalso
      have aux (p : K) (h : mask p=true) : lin false p y=0 := by simpa [mask] using h
      exact hy (triple_zero false i j k y hij hik hjk (aux i bi) (aux j bj) (aux k bk))
  have active (p : K) (h : mask p=b) : tilesSideP false p*ᵥy≠0 := by
    intro he
    have eh := (tilesSideP_kernel false p y).mp he
    have nn : lin false p y≠0 := by simpa [hb,mask] using h
    exact nn eh
  let M : Matrix I I ℂ := (cq.mapMatrix (triple true i j k))ᵀ
  have hdet : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_transpose,← RingHom.map_det]
    exact (map_ne_zero_iff _ cq.injective).mpr (triple_det true i j k hij hik hjk)
  let c := M⁻¹*ᵥα
  have hc : M*ᵥc=α := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mulVec]
  have e : M*ᵥc= c 0•(fun d => cq (left i d)) + c 1•(fun d => cq (left j d)) +
          c 2•(fun d => cq (left k d)) := by
    ext d
    simp [M,triple,side,Matrix.mulVec,dotProduct,Fin.sum_univ_three,cq,mul_comm]
  rw [← hc,e]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · have h : tilesLeftLine i≤⨆ k, ⨆ (_ : tilesSideP false k*ᵥy≠0), tilesLeftLine k :=
        le_iSup_of_le i (le_iSup_of_le (active i bi) le_rfl)
      exact h (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · have h : tilesLeftLine j≤⨆ k, ⨆ (_ : tilesSideP false k*ᵥy≠0), tilesLeftLine k :=
        le_iSup_of_le j (le_iSup_of_le (active j bj) le_rfl)
      exact h (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · have h : tilesLeftLine k≤⨆ k, ⨆ (_ : tilesSideP false k*ᵥy≠0), tilesLeftLine k :=
      le_iSup_of_le k (le_iSup_of_le (active k bk) le_rfl)
    exact h (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

#print axioms tiles_seed_cover
end
end LeanSuite.PPTSlot
