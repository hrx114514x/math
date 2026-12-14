import Suite.PPTV23MixSemigroupReset
import Suite.PPTV24ProbeDiamondPostcompose
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A R : Type} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Nonempty A]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "X" => Matrix (R×A) (R×A) ℂ
local notation "J" => PPTChoi.choi

theorem amplified_reset_cancels_reference_equal_marginal (G : L) (u : ℝ) (Z : X)
    (tr : ∀ r r' : R,(Matrix.of (fun a a' : A => Z (r,a) (r',a'))).trace=0) :
    amplifyChannel (mixDepolarize G u) Z=(u:ℂ)•amplifyChannel G Z := by
  ext i j
  simp [amplifyChannel,mixDepolarize,depolarizeMap_apply,tr,Matrix.smul_apply]

theorem nuclearSize_positive_scale_le {D : Type} [Fintype D] [DecidableEq D]
    (V : Matrix D D ℂ) (u : ℝ) (u0 : 0≤u) :
    nuclearSize ((u:ℂ)•V)≤u*nuclearSize V := by
  by_cases p : u=0
  · subst u
    let d : OuterDecomposition (0:Matrix D D ℂ) :=
      { I := Unit
        u := fun _ _ => 0
        v := fun _ _ => 0
        eq := by ext i j; simp [pairOuter] }
    have h := nuclearSize_le_cost d
    have c : d.cost=0 := by
      change (∑ _ : Unit,quadRoot (0:D→ℂ)*quadRoot (0:D→ℂ))=0
      simp [quadRoot,quadSize]
    rw [c] at h
    simpa using h
  have up : 0<u := lt_of_le_of_ne u0 (Ne.symm p)
  rw [mul_comm u]
  apply (div_le_iff₀ up).mp
  apply le_nuclearSize
  intro d
  apply (div_le_iff₀ up).mpr
  rw [mul_comm d.cost]
  have h := nuclearSize_le_cost (d.scale u)
  simpa [OuterDecomposition.scale_cost,abs_of_nonneg u0] using h

theorem exact_reset_reference_trace_contraction (G : L) (u : ℝ) (u0 : 0≤u)
    (cg : (J G).PosSemidef) (tg : ∀ x,(G x).trace=x.trace) (Z : X)
    (tr : ∀ r r' : R,(Matrix.of (fun a a' : A => Z (r,a) (r',a'))).trace=0) :
    nuclearSize (amplifyChannel (mixDepolarize G u) Z)≤u*nuclearSize Z := by
  rw [amplified_reset_cancels_reference_equal_marginal _ _ _ tr]
  exact (nuclearSize_positive_scale_le _ _ u0).trans
    (mul_le_mul_of_nonneg_left (probe_channel_amplified_nuclear_contract _ cg tg _) u0)

#print axioms exact_reset_reference_trace_contraction
end
end LeanSuite.PPTSlot
