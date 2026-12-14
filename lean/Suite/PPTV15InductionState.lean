import Suite.PPTV15ChainNormalize
import Suite.PPTV15RationalIntersection
import Suite.PPTV15TilesBaseWitness

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section

/-- Fixed finite data of the manuscript's induction, with rational
link certificates at every positive sufficiently small parameter. -/
structure PPTIndexState (m L : ℕ) where
  A : Type
  B : Type
  F : Type
  [fA : Fintype A]
  [fB : Fintype B]
  [fF : Fintype F]
  [dA : DecidableEq A]
  [dB : DecidableEq B]
  [dF : DecidableEq F]
  [nB : Nonempty B]
  [nF : Nonempty F]
  a : A→ℚ
  U : F→Submodule ℂ (A→ℂ)
  PA : F→Matrix A A ℂ
  PB : F→Matrix B B ℂ
  ratU : ∀ i,RationalColumnSpan (U i)
  paH : ∀ i,(PA i).IsHermitian
  paI : ∀ i,PA i*PA i=PA i
  pbH : ∀ i,(PB i).IsHermitian
  pbI : ∀ i,PB i*PB i=PB i
  paF : ∀ i v,PA i*ᵥv=v ↔ v∈U i
  cover : ∀ y : B→ℂ,y≠0 → (fun j => (a j:ℂ))∈⨆ i,⨆ (_ : PB i*ᵥy≠0),U i
  X : ℝ→Matrix (A×B) (A×B) ℂ
  ε : ℝ
  C : ℝ
  H : ℝ
  εpos : 0<ε
  Cnonneg : 0≤C
  Hnonneg : 0≤H
  chain : ∀ t, 0<t → t≤ε → RationalPPTChain m A B (X t)
  anchor : ∀ t, 0<t → t≤ε → LeanSuite.GlueV10.form (bobMarginal (X t))
    (fun j => (a j:ℂ)) (fun j => (a j:ℂ))=1
  trace : ∀ t, 0<t → t≤ε → (X t).trace.re≤C/t
  pair : ∀ t, 0<t → t≤ε → ∀ i,((PA i ⊗ₖ PB i)*X t).trace.re≤H*t^L

attribute [instance] PPTIndexState.fA PPTIndexState.fB PPTIndexState.fF PPTIndexState.dA PPTIndexState.dB
  PPTIndexState.dF PPTIndexState.nB PPTIndexState.nF

theorem PPTIndexState.a_ne_zero {m L : ℕ} (S : PPTIndexState m L) :
    (fun j => (S.a j:ℂ))≠0 := by
  intro h
  have hh := S.anchor S.ε S.εpos le_rfl
  rw [h] at hh
  simp [LeanSuite.GlueV10.form] at hh

open PPTTiles

private theorem tilesLeftLine_eq_fixed (k : K) (v : I→ℂ) :
    tilesSideP true k*ᵥv=v ↔ v∈tilesLeftLine k := by
  constructor
  · intro h
    have hh := rational_projector_apply_into_span (tilesSideCol true k) v
    obtain ⟨w,hw⟩ := hh
    change _=tilesSideP true k*ᵥv at hw
    apply Submodule.mem_span_singleton.mpr
    refine ⟨w (),?_⟩
    rw [← h,← hw]
    ext i
    simp [Matrix.mulVec,dotProduct,cplxRatBasis,tilesSideCol,cq,side,tilesSideP,mul_comm]
  · exact tilesLeftLine_projection_fixes k v

/-- Base state for every requested error exponent: the actual
normalized rational Tiles certificate gives identically zero pair
costs. -/
def actual_tiles_induction_base (L : ℕ) : PPTIndexState 1 L := by
  let a : I→ℚ := Pi.single 0 1
  have eq : (fun j => (a j:ℂ))=tilesAnchor := by
    ext i
    by_cases h : i=0 <;> simp [a,tilesAnchor,Pi.single_apply,h]
  refine {
    A := I
    B := I
    F := K
    a := a
    U := tilesLeftLine
    PA := tilesSideP true
    PB := tilesSideP false
    ratU := tilesLeftLine_rational
    paH := tilesSideP_hermitian true
    paI := tilesSideP_idempotent true
    pbH := tilesSideP_hermitian false
    pbI := tilesSideP_idempotent false
    paF := tilesLeftLine_eq_fixed
    cover := fun y hy => ?_
    X := fun _ => normalizedTilesC
    ε := 1
    C := 24/7
    H := 0
    εpos := by norm_num
    Cnonneg := by norm_num
    Hnonneg := le_rfl
    chain := fun _ _ _ => RationalPPTChain.one ⟨normalizedTiles_psd,normalizedTiles_ppt.1,
      normalizedTiles_ppt.2,fun i j => ⟨normalizedTilesQ i j,rfl⟩⟩
    anchor := fun _ _ _ => by rw [eq,normalizedTiles_anchor]
    trace := fun t ht ht1 => ?_
    pair := fun t _ _ i => by rw [normalizedTiles_pair_trace_zero]; simp
  }
  · rw [eq]
    exact tiles_seed_cover _ y hy
  · rw [normalizedTiles_trace]
    norm_num
    exact (le_div_iff₀ ht).mpr (by nlinarith)

#print axioms actual_tiles_induction_base
end
end LeanSuite.PPTSlot
