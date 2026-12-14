import Suite.PPTV23ReversibleEndpointAssembly

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

theorem hs_choi_symmetric_full {K : Type} [Fintype K] [DecidableEq K]
    (G : Matrix K K ℂ→ₗ[ℂ]Matrix K K ℂ) (h : HSSelfAdjoint G) :
    hsAdjointChoi (J G)=J G := by
  have e := superMatrix_selfAdjoint_hermitian G h
  ext p q
  change star (G (Matrix.stdBasisMatrix p.2 q.2 1) p.1 q.1) =
    G (Matrix.stdBasisMatrix p.1 q.1 1) p.2 q.2
  rw [←superMatrix_entry_basis G (p.1,q.1) (p.2,q.2),←superMatrix_entry_basis G (p.2,q.2) (p.1,q.1)]
  exact congrFun (congrFun e (p.2,q.2)) (p.1,q.1)

theorem reversibleReadout_hs_reverse (q : I→I→ℝ) (G : I→I→L)
    (d t : ℝ) (qs : ∀ i j,q i j=q j i) (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i))
    (i j : I) :
    hsAdjointChoi (J (reversibleReadout q G d t i j))=J (reversibleReadout q G d t j i) := by
  simp only [reversibleReadout,choi_mapFromChoi]
  have e := hs_choi_symmetric_full _ (expGenerator_hsSelfAdjoint _ (source_reversible_generator_HS q G d qs gs) t)
  ext p r
  exact congrFun (congrFun e (pairBlockEmbed (fun _ : I => A) j i p))
    (pairBlockEmbed (fun _ : I => A) j i r)

theorem hsAdjointChoi_strict (X : C) (p : X.PosDef) : (hsAdjointChoi X).PosDef := by
  let e : A×A ≃ A×A := Equiv.prodComm A A
  let c := swapParties X
  have eq : hsAdjointChoi X=cᵀ := by
    ext u v
    exact congrFun (congrFun p.isHermitian (e v)) (e u)
  rw [eq]
  apply Matrix.PosDef.transpose
  have i : Nonempty (A×A) := ⟨(Classical.choice ‹Nonempty A›,Classical.choice ‹Nonempty A›)⟩
  letI := i
  obtain ⟨ε,ep,h⟩ := posDef_margin_exists X p
  have ee : (X-(ε:ℂ)•(1:C)).submatrix e e=c-(ε:ℂ)•(1:C) := by
    ext p q
    change X (e p) (e q)-(ε:ℂ)*(1:C) (e p) (e q)=X (e p) (e q)-(ε:ℂ)*(1:C) p q
    simp only [Matrix.one_apply,e.injective.eq_iff]
  have h0 := h.submatrix e
  rw [ee] at h0
  have h1 : ((ε:ℂ)•(1:C)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal (fun _ => Complex.pos_iff.mpr ⟨ep,by simp⟩)
  simpa using Matrix.PosDef.posSemidef_add h0 h1

theorem reversibleReadout_strict_reverse (q : I→I→ℝ) (G : I→I→L)
    (d t : ℝ) (qs : ∀ i j,q i j=q j i) (gs : ∀ i j,hsAdjointChoi (J (G i j))=J (G j i))
    (i j : I) (p : (ptWord (J (reversibleReadout q G d t i j))).PosDef) :
    (ptWord (J (reversibleReadout q G d t j i))).PosDef := by
  let X : C := J (reversibleReadout q G d t i j)
  have e : J (reversibleReadout q G d t j i)=hsAdjointChoi X :=
    (reversibleReadout_hs_reverse q G d t qs gs i j).symm
  rw [e]
  have comm (Y : C) : ptWord (hsAdjointChoi Y)=hsAdjointChoi (ptLabel Y) := by
    ext u v
    rfl
  rw [comm]
  apply hsAdjointChoi_strict
  have pa : (ptWord X).PosDef := p
  exact pa.transpose


#print axioms reversibleReadout_strict_reverse
end
end LeanSuite.PPTSlot
