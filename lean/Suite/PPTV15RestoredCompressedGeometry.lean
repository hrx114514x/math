import Suite.PPTV15RestoredCoverGeometry
import Suite.PPTV15OrdinaryListRational
import Suite.PPTV15RationalCombinedBasis
import Suite.PPTV15CompressionCover

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {R A B F : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype F]
variable [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq F] [Nonempty F]
local notation "H" => R×R×F×F

theorem restoredPairFirst_rational (α : A→ℂ) (U : F→Submodule ℂ (A→ℂ))
    (q₀ : AllTests (R:=R) α U) (k : ℕ) (p : Option (Fin k×H)) :
    RationalColumnSpan (restoredPairFirst α U q₀ k p) := by
  classical
  let a := ordinaryAnchor α U q₀
  let D := diffSpace a (ordinaryAnchor α U)
  have hD : RationalColumnSpan D := rationalColumnSpan_diffSpace _ _
    (ordinaryAnchor_coeffRat α U q₀) (ordinaryAnchor_coeffRat α U)
  cases p with
  | none => exact rational_productWordSpan _ (fun _ => hD)
  | some p =>
    exact rational_restored_wordSpan D a p.1 _ hD (ordinaryFirst_rational α U p.2)
      (ordinaryAnchor_coeffRat α U q₀)

def restoredCompressionSpace (α : A→ℂ) (U : F→Submodule ℂ (A→ℂ))
    (q₀ : AllTests (R:=R) α U) (k : ℕ) :
    Submodule ℂ (Tensor (Fin k) (AllTests (R:=R) α U×H)) :=
  Submodule.span ℂ {pureTensor fun _ : Fin k => ordinaryAnchor α U q₀} ⊔
    ⨆ p : Option (Fin k×H),restoredPairFirst α U q₀ k p

/-- The literal compression span in §5 has a rational injective
basis, the new anchor has rational coordinates, and all restored
displayed pairs satisfy the cover in the compressed coordinates. -/
theorem actual_restored_compression_geometry (PB : F→Matrix B B ℂ) (α : A→ℂ)
    (U : F→Submodule ℂ (A→ℂ)) (q₀ : AllTests (R:=R) α U)
    (cover : ∀ y : B→ℂ, y≠0 → α∈⨆ i, ⨆ (_ : PB i*ᵥy≠0), U i)
    (count : Fintype.card R=64*(Fintype.card F*Fintype.card F)) (k : ℕ) :
    let D := Fin k→AllTests (R:=R) α U×H
    ∃ n : ℕ, ∃ E : Matrix D (Fin n) ℚ,
      Function.Injective (fun v : Fin n→ℚ => E*ᵥv) ∧
      (∀ v,v∈restoredCompressionSpace α U q₀ k ↔ ∃ z, cplxRatBasis E*ᵥz=v) ∧
      ∃ a : Fin n→ℚ,
        cplxRatBasis E*ᵥ(fun j => (a j:ℂ))=pureTensor (fun _ : Fin k => ordinaryAnchor α U q₀) ∧
        let V (p : Option (Fin k×H)) := (restoredPairFirst α U q₀ k p).comap (cplxRatBasis E).mulVecLin
        (∀ p,RationalColumnSpan (V p)) ∧
        (∀ y : Tensor (Fin k) (R→B), y≠0 →
          (fun j => (a j:ℂ))∈⨆ p,⨆ (_ : restoredPairBob PB k p*ᵥy≠0),V p) := by
  classical
  dsimp only
  let D := Fin k→AllTests (R:=R) α U×H
  let a₀ := pureTensor (fun _ : Fin k => ordinaryAnchor α U q₀)
  have aR (x : D) : CoeffRat (a₀ x) := coeffRat_finset_prod Finset.univ _
    (fun i _ => ordinaryAnchor_coeffRat α U q₀ (x i))
  have hC : RationalColumnSpan (restoredCompressionSpace α U q₀ k) := rational_column_span_sup _ _
    (rationalColumnSpan_line _ aR) (rational_column_span_finite_iSup _ (restoredPairFirst_rational α U q₀ k))
  obtain ⟨n,E,hi,hRange⟩ := rational_column_span_independent_basis _ hC
  have ea : a₀∈restoredCompressionSpace α U q₀ k := Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_singleton _))
  have ep (p : Option (Fin k×H)) (u : D→ℂ) (hu : u∈restoredPairFirst α U q₀ k p) :
      ∃ z,cplxRatBasis E*ᵥz=u :=
    (hRange u).mp (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem p hu))
  obtain ⟨a,ha⟩ := rational_compression_anchor_coordinates E hi a₀ aR ((hRange _).mp ea)
  refine ⟨n,E,hi,hRange,a,ha,fun p => rational_compression_coordinate_space E hi _
    (restoredPairFirst_rational α U q₀ k p) (ep p),?_⟩
  apply exact_cover_compress E hi (restoredPairFirst α U q₀ k) ep _
    (fun p y => restoredPairBob PB k p*ᵥy)
  intro y hy
  rw [ha]
  exact restored_pair_cover_actual PB α U q₀ cover count k y hy

#print axioms actual_restored_compression_geometry
end
end LeanSuite.PPTSlot
