import Suite.PPTV23ReversibleDiscreteLine
import Suite.PPTV22PaddedCertificate
import Suite.PPTV22LinkMarginals

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {N : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
local notation "I" => Fin (N+1)
local notation "H" => (fun _ : I => A)
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "D" => (depolarizeMap : L)
local notation "J" => PPTChoi.choi

theorem adjoint_bistochastic_rational (F : L) (fu : F 1=1) (ft : ∀ X,(F X).trace=X.trace)
    (p : RationalPPTLink (J F)) :
    let R := mapFromChoi (hsAdjointChoi (J F))
    R 1=1 ∧ (∀ X,(R X).trace=X.trace) ∧ RationalPPTLink (J R) := by
  have e : mapFromChoi (J F)=F := choi_injective_actual (choi_mapFromChoi _)
  have u : LeanSuite.GlueV10.marginalR (J F)=1 := by rw [← actual_output_marginal,e,fu]
  have t : LeanSuite.GlueV10.marginalL (J F)=1 := by
    ext i j
    have h := ft (Matrix.stdBasisMatrix i j 1)
    simpa [PPTChoi.choi,LeanSuite.GlueV10.marginalL,Matrix.trace,Matrix.stdBasisMatrix,Matrix.one_apply,
      Matrix.diag_apply,ite_and,eq_comm] using h
  dsimp only
  rw [actual_output_marginal,real_hsAdjoint_outgoing _ p.2.2.2,t,choi_mapFromChoi]
  exact ⟨rfl,fun X => by rw [actual_input_trace_marginal,real_hsAdjoint_incoming _ p.2.2.2,u,Matrix.transpose_one,one_mul],
    hsAdjointChoi_link _ p⟩

theorem line_PPT (q : ℝ) (q0 : 0≤q) (q1 : q≤1/2) (F R : L)
    (hp : RationalPPTLink (J F)) (rp : RationalPPTLink (J R)) :
    let X := J (assembledBlockLinearMap H (lineBlocks q F R))
    X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X := by
  have s (i j : I) : let X := J (lineBlocks q F R i j)
      X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X := by
    have h : RationalPPTLink (J (lineStep F R i j)) := by
      unfold lineStep
      split_ifs
      · exact hp
      · exact rp
      · exact depolarize_choi_rational_ppt
    dsimp only
    rw [lineBlocks,choi_smul_linear]
    have w0 := lineWeight_nonneg q q0 q1 i j
    refine ⟨LeanSuite.GlueV10.real_smul_psd _ w0 h.1,by rw [ptWord_smul,h.2.1],?_⟩
    change ((lineWeight q i j:ℝ):ℂ) • ptLabel (J (lineStep F R i j)) = _
    rw [h.2.2.1]
  exact assembled_choi_both_pt H _ (fun i j => (s i j).1) (fun i j => (s i j).2.1)
    (fun i j => (s i j).2.2)

#print axioms adjoint_bistochastic_rational
#print axioms line_PPT
end
end LeanSuite.PPTSlot
