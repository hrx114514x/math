import Suite.PPTProductZerosRectangularProjectedPanel

namespace LeanSuite.PPTSlot
open Matrix Finset
open scoped Matrix BigOperators ComplexOrder

/-- A single original positive pencil parameter already supplies all
input-side conditions of the unextendible rectangular product list.
PPT composition of the rectangular links requires a separate map lemma. -/
theorem pencil_original_rectangular_seed_panel (r s : ℕ) (hr : 2≤r) (hs : 2≤s)
    (shape : r+s+1≤r*s) (ε : ℝ) (E : 0<ε) :
    letI : DecidableEq (Fin (r+s)) := (inferInstance : LinearOrder (Fin (r+s))).toDecidableEq
    let d : Fin (r+s)→ℝ := fun i=>(2:ℝ)^i.val
    ∃ s₀ : Fin (r+s)→ℝ,∃ h : ℝ,0<h ∧ h<ε ∧
      let X := growingSeedGram d (growingSeedQ d s₀ h) h s₀
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧
      ∃ Z : Sym2 (Fin (r+s))→ℂ × ℂ × ℂ × (Fin (r+s)→ℂ),
         (∀ i,star (Z i)=Z i ∧ (Z i).2.2.2≠0 ∧
           X*ᵥprodVec (growingSeedChart (Z i).2.1 (Z i).2.2.1) (Z i).2.2.2=0) ∧
         (∀ i,pencilActualProjectedPoint r (Z i)≠0 ∧ pencilActualProjectedPoint s (Z i)≠0 ∧
           star (pencilActualProjectedPoint r (Z i))=pencilActualProjectedPoint r (Z i) ∧
           star (pencilActualProjectedPoint s (Z i))=pencilActualProjectedPoint s (Z i)) ∧
         ∀ (u : PencilInputPowerHist r→ℂ) (v : PencilInputPowerHist s→ℂ),u≠0 → v≠0 →
           ∃ i,(∑ a,pencilActualProjectedPoint r (Z i) a*star (u a))*
             (∑ b,pencilActualProjectedPoint s (Z i) b*star (v b))≠0 := by
  classical
  obtain ⟨s₀,h,hp,hε,ps,PT1,PT2,Z,HZ,D⟩ :=
    product_zeros_pencil_every_degree_all_minors (r+s) (by omega) ε E
  refine ⟨s₀,h,hp,hε,ps,PT1,PT2,Z,HZ,?_,?_⟩
  · intro i
    exact ⟨pencil_actual_projected_point_nonzero r _,pencil_actual_projected_point_nonzero s _,
      pencil_actual_projected_point_real r _ (HZ i).1,pencil_actual_projected_point_real s _ (HZ i).1⟩
  · exact pencil_original_projected_panel_unextendible (by omega) (by omega) shape Z D

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_original_rectangular_seed_panel
