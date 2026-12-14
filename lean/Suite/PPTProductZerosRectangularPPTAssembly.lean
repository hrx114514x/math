import Suite.PPTProductZerosCompressedPPTMap

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1900000
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem pencil_mapFromChoi_original (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) :
    mapFromChoi (PPTChoi.choi F)=F := by
  apply choi_injective_actual
  rw [choi_mapFromChoi]

theorem pencil_map_input_of_choi_fixed (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (fixed : ptLabel (PPTChoi.choi F)=PPTChoi.choi F) (M : Matrix A A ℂ) :
    F Mᵀ= F M := by
  simpa only [pencil_mapFromChoi_original] using
    pencil_mapFromChoi_input_transpose (PPTChoi.choi F) fixed M

theorem pencil_map_output_of_choi_fixed (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (fixed : ptWord (PPTChoi.choi F)=PPTChoi.choi F) (M : Matrix A A ℂ) :
    (F M)ᵀ= F M := by
  simpa only [pencil_mapFromChoi_original] using
    pencil_mapFromChoi_output_transpose (PPTChoi.choi F) fixed M

theorem pencil_choi_hsAdjoint_both_fixed (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (Z : pencilBothFixedChoi F) :
    pencilBothFixedChoi (mapFromChoi (hsAdjointChoi (PPTChoi.choi F))) := by
  change (PPTChoi.choi F).PosSemidef ∧ _ at Z
  unfold pencilBothFixedChoi
  simp only [choi_mapFromChoi]
  refine ⟨?_,?_,?_⟩
  · let X := swapParties (PPTChoi.choi F)
    have P := swapParties_psd _ Z.1
    have E : X.map star=Xᵀ := by
      ext i j
      exact congrFun (congrFun P.isHermitian j) i
    change (X.map star).PosSemidef
    rw [E]
    exact P.transpose
  · ext ⟨i,a⟩ ⟨j,b⟩
    exact congrArg star (congrFun (congrFun Z.2.2 (a,i)) (b,j))
  · ext ⟨i,a⟩ ⟨j,b⟩
    exact congrArg star (congrFun (congrFun Z.2.1 (a,i)) (b,j))

theorem pencil_real_congruence_post_both_fixed
    (F : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (Z : pencilBothFixedChoi F)
    (U : Matrix C B ℂ) (real : ∀ c b,star (U c b)=U c b) :
    pencilBothFixedChoi ((preCongruence U).comp F) := by
  refine ⟨?_,pencil_choi_label_fixed_of_input _ ?_,pencil_choi_word_fixed_of_output _ ?_⟩
  · rw [entryContract_from_Choi]
    exact entryContract_psd _ _ Z.1 (pencil_congruence_choi_psd U)
  · intro M
    change preCongruence U (F Mᵀ)=_
    rw [pencil_map_input_of_choi_fixed F Z.2.1 M]
    rfl
  · intro M
    change (preCongruence U (F M))ᵀ=_
    rw [pencil_real_preCongruence_transpose U real,pencil_map_output_of_choi_fixed F Z.2.2 M]
    rfl

section physical
variable {B₀ : Type} [Fintype B₀] [LinearOrder B₀]
variable {r s : ℕ}

def pencilRectangularS (n : ℕ) (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ) :
    Matrix (PencilInputPowerHist n) (PencilInputPowerHist n) ℂ →ₗ[ℂ]
      Matrix (PencilWedgeIndex B₀ n) (PencilWedgeIndex B₀ n) ℂ := by
  classical
  exact pencilCompressedMap (partyTensorPower (fun _ : Fin n=>X))
    (pencilInputSymInclusionC n) (pencilAntisymInclusion B₀ n)

theorem pencil_rectangular_S_both_fixed (n : ℕ) (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X) :
    pencilBothFixedChoi (pencilRectangularS n X) := by
  classical
  apply pencil_compressed_map_both_fixed
  · exact partyTensorPower_pos _ (fun _=>pos)
  · rw [ptLabel_partyTensorPower,L]
  · rw [ptWord_partyTensorPower,R]
  · intro u a; exact Complex.conj_ofReal _
  · exact pencil_antisym_inclusion_real n

def pencilRectangularPhi (r : ℕ) (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ) :=
  (pencilRectangularS r X).comp (pencilTranspose (PencilInputPowerHist r))

def pencilRectangularR (e : Fin r⊕Fin s ≃ B₀) (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ) :=
  (preCongruence (pencilComplementHodge e)).comp
    ((pencilTranspose (PencilWedgeIndex B₀ s)).comp (pencilRectangularS s X))

def pencilRectangularPsi (e : Fin r⊕Fin s ≃ B₀) (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ) :
    Matrix (PencilWedgeIndex B₀ r) (PencilWedgeIndex B₀ r) ℂ→ₗ[ℂ]
      Matrix (PencilInputPowerHist s) (PencilInputPowerHist s) ℂ := by
  classical
  exact mapFromChoi (hsAdjointChoi (PPTChoi.choi (pencilRectangularR e X)))

theorem pencil_rectangular_Phi_eq_S (r : ℕ) (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X) :
    pencilRectangularPhi r X=pencilRectangularS r X := by
  classical
  ext M : 1
  exact pencil_map_input_of_choi_fixed _ (pencil_rectangular_S_both_fixed r X pos L R).2.1 M

theorem pencil_rectangular_hodge_real (e : Fin r⊕Fin s ≃ B₀)
    (S : PencilWedgeIndex B₀ r) (T : PencilWedgeIndex B₀ s) :
    star (pencilComplementHodge e S T)=pencilComplementHodge e S T := by
  simp only [pencilComplementHodge,Matrix.of_apply]
  split_ifs
  · exact (pencil_hodge_sign_real_square e S).1
  · simp

theorem pencil_rectangular_R_both_fixed (e : Fin r⊕Fin s ≃ B₀) (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X) :
    pencilBothFixedChoi (pencilRectangularR e X) := by
  classical
  have hs := pencil_rectangular_S_both_fixed s X pos L R
  have eq : pencilRectangularR e X =
      (preCongruence (pencilComplementHodge e)).comp (pencilRectangularS s X) := by
    ext M : 1
    change preCongruence _ (pencilRectangularS s X M)ᵀ=_
    rw [pencil_map_output_of_choi_fixed _ hs.2.2]
    rfl
  rw [eq]
  exact pencil_real_congruence_post_both_fixed _ hs _ (pencil_rectangular_hodge_real e)

theorem pencil_rectangular_both_PPT_links (e : Fin r⊕Fin s ≃ B₀) (X : Matrix (Fin 3×B₀) (Fin 3×B₀) ℂ)
    (pos : X.PosSemidef) (L : ptLabel X=X) (R : ptWord X=X) :
    pencilBothFixedChoi (pencilRectangularPhi r X) ∧ pencilBothFixedChoi (pencilRectangularPsi e X) := by
  classical
  refine ⟨?_,pencil_choi_hsAdjoint_both_fixed _ (pencil_rectangular_R_both_fixed e X pos L R)⟩
  rw [pencil_rectangular_Phi_eq_S r X pos L R]
  exact pencil_rectangular_S_both_fixed r X pos L R

end physical
#print axioms pencil_rectangular_both_PPT_links
end
end LeanSuite.PPTSlot
