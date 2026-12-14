import Suite.PPTActivationSeed
import Suite.PPTActivationForwardBellGap
import Suite.PPTActivationConverseNormalized
namespace PPTActivationForward
open LeanSuite.PPTSlot
open PPTActivationFiniteGame (unitColumn unitColumn_norm converse_slotEvaluation_smul)
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem activation_unnormalized_nonzero_inputs {A B I : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I]
    (R : Matrix (A×B) (A×B) ℂ) (rp : R.PosSemidef) (rt : R.trace=1)
    (a : I→A→ℂ) (b : I→B→ℂ) (zeros : ∀ i,R*ᵥPPTProductKernel.tensor (a i) (b i)=0)
    (un : ProductListUnextendible a b) : Nonempty (ActualPerfectTensorGame R) := by
  classical
  let J := {i : I // a i≠0}
  let aa : J→A→ℂ := fun i => unitColumn (a i.val)
  let bb : J→B→ℂ := fun i => b i.val
  apply activation_forward_actual R rp rt aa bb (fun i=>unitColumn_norm _ i.property)
  · intro i
    let c : ℂ := (((Real.sqrt (quadSize (a i.val)))⁻¹:ℝ):ℂ)
    have E : PPTProductKernel.tensor (aa i) (bb i)=c•PPTProductKernel.tensor (a i.val) (b i.val) := by
      funext j
      simp only [aa,bb,unitColumn,PPTProductKernel.tensor, Pi.smul_apply,smul_eq_mul,c,mul_assoc]
    rw [E,Matrix.mulVec_smul,zeros,smul_zero]
  · intro x y hx hy
    obtain ⟨i,ai,bi⟩ := un x y hx hy
    have an : a i≠0 := by
      intro e
      apply ai
      simp [e,dotProduct]
    let ii : J := ⟨i,an⟩
    refine ⟨ii,?_,bi⟩
    let c : ℂ := (((Real.sqrt (quadSize (a i)))⁻¹:ℝ):ℂ)
    change slotEvaluation (c•a i) x≠0
    rw [converse_slotEvaluation_smul]
    exact mul_ne_zero (star_ne_zero.mpr (by
      dsimp [c]; exact_mod_cast (inv_ne_zero (Real.sqrt_pos.2 (quadSize_pos_of_ne_zero _ an)).ne' :
        (Real.sqrt (quadSize (a i)))⁻¹≠0))) ai

theorem actual_six_by_ten_seed_has_perfect_game :
    Nonempty (ActualPerfectTensorGame PPTActivationSeed.normalizedSeed) := by
  obtain ⟨p,tr,a,b,hker,hun⟩ := PPTActivationSeed.normalized_seed_kernel_tests
  exact activation_unnormalized_nonzero_inputs _ p tr a b hker hun

theorem actual_six_by_ten_seed_functor_gap :
    ∃ G : ActualPerfectTensorGame PPTActivationSeed.normalizedSeed,
      0<G.uniformQuestionMass ∧
      ∀ (f : G.QA→G.AA) (g : G.QB→G.AB), G.uniformQuestionMass≤G.deterministicError f g := by
  obtain ⟨G⟩ := actual_six_by_ten_seed_has_perfect_game
  exact ⟨G,actual_uniform_game_error_positive G,actual_uniform_deterministic_error_bound G⟩

#print axioms activation_unnormalized_nonzero_inputs
#print axioms actual_six_by_ten_seed_has_perfect_game
#print axioms actual_six_by_ten_seed_functor_gap
end
end PPTActivationForward
