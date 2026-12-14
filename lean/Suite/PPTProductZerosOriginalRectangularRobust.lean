import Suite.PPTProductZerosRectangularOriginalSeed
import Suite.PPTProductZerosRectangularCompositionBridge
import Suite.PPTProductZerosRectangularAnchorNonzero

namespace LeanSuite.PPTSlot
open Finset Matrix
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 400000


theorem pencil_robust_panel_node_eq {b : ℕ} (n : ℕ)
    (z : ℂ × ℂ × ℂ × (Fin b→ℂ)) :
    pencilActualProjectedPoint n z=
      pencilRectangularNode n (growingSeedChart z.2.1 z.2.2.1) := by
  funext a
  unfold pencilActualProjectedPoint pencilRectangularNode pencilInputSymCoordinates
  rw [pencil_actual_input_projected_monomial,pencil_input_tensor_hist_monomial,a.property.choose_spec]

theorem pencil_robust_chart_real {b : ℕ}
    (z : ℂ × ℂ × ℂ × (Fin b→ℂ)) (H : star z=z) :
    ∀ i,star (growingSeedChart z.2.1 z.2.2.1 i)=growingSeedChart z.2.1 z.2.2.1 i := by
  have ha : star z.2.1=z.2.1 := congrArg (fun p : ℂ × ℂ × ℂ × (Fin b→ℂ)=>p.2.1) H
  have ht : star z.2.2.1=z.2.2.1 := congrArg (fun p : ℂ × ℂ × ℂ × (Fin b→ℂ)=>p.2.2.1) H
  intro i
  fin_cases i <;> simp [growingSeedChart,ha,ht]

def PencilRobustRectangularResult (B : Type) [Fintype B] [LinearOrder B] (r s : ℕ) : Prop :=
    ∃ Φ : Matrix (PencilInputPowerHist r) (PencilInputPowerHist r) ℂ→ₗ[ℂ]
        Matrix (PencilWedgeIndex B r) (PencilWedgeIndex B r) ℂ,
    ∃ Ψ : Matrix (PencilWedgeIndex B r) (PencilWedgeIndex B r) ℂ→ₗ[ℂ]
        Matrix (PencilInputPowerHist s) (PencilInputPowerHist s) ℂ,
    pencilBothFixedChoi Φ ∧ pencilBothFixedChoi Ψ ∧ pencilBothFixedChoi (Ψ.comp Φ) ∧
    PPTChoi.choi (Ψ.comp Φ)≠0 ∧
    ∃ a : Sym2 B→PencilInputPowerHist r→ℂ,
    ∃ b : Sym2 B→PencilInputPowerHist s→ℂ,
      (∀ i,a i≠0 ∧ b i≠0 ∧ PPTChoi.choi (Ψ.comp Φ)*ᵥprodVec (a i) (b i)=0) ∧
      ∀ (u : PencilInputPowerHist r→ℂ) (v : PencilInputPowerHist s→ℂ),u≠0 → v≠0 →
        ∃ i,(∑ c,a i c*star (u c))*(∑ d,b i d*star (v d))≠0

theorem pencil_robust_rectangular_from_nodes {B : Type} [Fintype B] [LinearOrder B] {r s : ℕ}
    (e : Fin r⊕Fin s ≃ B)
    (X : Matrix (Fin 3×B) (Fin 3×B) ℂ)
    (P : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X)
    (anchor : mapFromChoi X (pencilInputProjector pencilRectangularAnchor)=1)
    (x : Sym2 B → Fin 3→ℂ) (y : Sym2 B → B→ℂ)
    (H : ∀ i, (∀ j,star (x i j)=x i j) ∧ y i≠0 ∧ X*ᵥprodVec (x i) (y i)=0)
    (N : ∀ i,pencilRectangularNode r (x i)≠0 ∧ pencilRectangularNode s (x i)≠0)
    (U : ∀ (u : PencilInputPowerHist r→ℂ) (v : PencilInputPowerHist s→ℂ),u≠0 → v≠0 →
      ∃ i,(∑ a,pencilRectangularNode r (x i) a*star (u a))*
        (∑ b,pencilRectangularNode s (x i) b*star (v b))≠0) :
    PencilRobustRectangularResult B r s := by
  classical
  let Φ := pencilRectangularPhi r X
  let Ψ := pencilRectangularPsi e X
  let M := PPTChoi.choi (Ψ.comp Φ)
  have A : pencilBothFixedChoi Φ ∧ pencilBothFixedChoi Ψ :=
    pencil_rectangular_both_PPT_links e X P L R
  have C : pencilBothFixedChoi (Ψ.comp Φ) :=
    pencil_rectangular_composition_both_fixed e X P L R
  have F : M ≠ 0 := pencil_rectangular_comp_choi_nonzero e X P L R anchor
  have ker (i : Sym2 B) :
      M *ᵥ prodVec (pencilRectangularNode r (x i)) (pencilRectangularNode s (x i)) = 0 :=
    pencil_rectangular_true_product_kernel e X P L R _ _ (H i).1 (H i).2.1 (H i).2.2
  exact ⟨Φ, Ψ, A.1, A.2, C, F, fun i => pencilRectangularNode r (x i),
    fun i => pencilRectangularNode s (x i), fun i => ⟨(N i).1, (N i).2, ker i⟩, U⟩

theorem pencil_robust_original_rectangular_compositions (r s : ℕ) (hr : 2≤r) (hs : 2≤s)
    (shape : r+s+1≤r*s) : PencilRobustRectangularResult (Fin (r+s)) r s := by
  classical
  letI : DecidableEq (Fin (r+s)) := (inferInstance : LinearOrder (Fin (r+s))).toDecidableEq
  obtain ⟨s₀,h,_,_,P,R,L,Z,HZ,N,U⟩ :=
    pencil_original_rectangular_seed_panel r s hr hs shape 1 (by norm_num)
  let d : Fin (r+s)→ℝ := fun i=>(2:ℝ)^i.val
  let X := growingSeedGram d (growingSeedQ d s₀ h) h s₀
  let e : Fin r⊕Fin s ≃ Fin (r+s) := finSumFinEquiv
  have CS : mapFromChoi X (pencilInputProjector pencilRectangularAnchor) = 1 :=
    growing_seed_anchor_slice_identity d (growingSeedQ d s₀ h) h s₀
  let x := fun i => growingSeedChart (Z i).2.1 (Z i).2.2.1
  let y := fun i => (Z i).2.2.2
  have E (n : ℕ) (i : Sym2 (Fin (r+s))) :
      pencilActualProjectedPoint n (Z i) = pencilRectangularNode n (x i) :=
    pencil_robust_panel_node_eq n (Z i)
  have NR : ∀ i, pencilRectangularNode r (x i) ≠ 0 ∧ pencilRectangularNode s (x i) ≠ 0 := by
    intro i
    rw [← E r i, ← E s i]
    exact ⟨(N i).1,(N i).2.1⟩
  have UR (u : PencilInputPowerHist r→ℂ) (v : PencilInputPowerHist s→ℂ) (nu : u≠0) (nv : v≠0) :
      ∃ i,(∑ a,pencilRectangularNode r (x i) a*star (u a))*
        (∑ b,pencilRectangularNode s (x i) b*star (v b))≠0 := by
    obtain ⟨i,ha⟩ := U u v nu nv
    exact ⟨i, by rwa [← E r i, ← E s i]⟩
  exact pencil_robust_rectangular_from_nodes e X P L R CS x y
    (fun i => ⟨pencil_robust_chart_real _ (HZ i).1, (HZ i).2⟩) NR UR

end
end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_robust_original_rectangular_compositions
#print axioms LeanSuite.PPTSlot.pencil_robust_rectangular_from_nodes
