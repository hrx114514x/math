import Suite.PPTV24SpectralEntropyConcavity
import Suite.PPTV23MixSemigroupReset
import Suite.PPTV23PSDSeries
import Suite.PPTV22DiamondBound
import Suite.PPTV22LinkMarginals
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype R] [DecidableEq R]
local notation "M" => Matrix A A ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "C" => Matrix (R×A) (R×A) ℂ
local notation "J" => PPTChoi.choi

def amplifiedEndo (G : L) : C→ₗ[ℂ]C where
  toFun := amplifyChannel G
  map_add' X Y := by
    ext i j
    change G (Matrix.of (fun a a' => (X+Y) (i.1,a) (j.1,a'))) i.2 j.2=_
    exact congrFun (congrFun (map_add G
      (Matrix.of (fun a a' => X (i.1,a) (j.1,a')))
      (Matrix.of (fun a a' => Y (i.1,a) (j.1,a')))) _) _
  map_smul' c X := by
    ext i j
    change G (Matrix.of (fun a a' => (c•X) (i.1,a) (j.1,a'))) i.2 j.2=_
    exact congrFun (congrFun (map_smul G c
      (Matrix.of (fun a a' => X (i.1,a) (j.1,a')))) _) _

theorem amplifiedEndo_pos (G : L) (gp : (J G).PosSemidef) (X : C) (xp : X.PosSemidef) :
    (amplifiedEndo G X).PosSemidef := by
  obtain ⟨K,hK⟩ := channel_kraus_actual G gp
  change (amplifyChannel G X).PosSemidef
  rw [amplify_actual_kraus G K hK]
  exact psd_finite_sum_actual _ _ (fun _ _ => xp.mul_mul_conjTranspose_same _)

theorem amplifiedEndo_unital (G : L) (h : G 1=1) : amplifiedEndo (R:=R) G 1=1 := by
  ext i j
  have H : Matrix.of (fun a a' => (1:C) (i.1,a) (j.1,a')) =
      if i.1=j.1 then (1:M) else 0 := by
    ext a a'
    by_cases e : i.1=j.1 <;> simp [Matrix.one_apply,e,Prod.ext_iff]
  change G (Matrix.of (fun a a' => (1:C) (i.1,a) (j.1,a'))) i.2 j.2=_
  rw [H]
  by_cases e : i.1=j.1 <;> simp [Matrix.one_apply,e,Prod.ext_iff,h]

theorem amplifiedEndo_marginal (G : L) (h : ∀ X,(G X).trace=X.trace) (X : C) :
    marginalL (amplifiedEndo G X)=marginalL X := by
  ext r s
  change (G (Matrix.of (fun a a' => X (r,a) (s,a')))).trace=
    (Matrix.of (fun a a' => X (r,a) (s,a')) : M).trace
  exact h _

theorem amplifiedEndo_trace (G : L) (h : ∀ X,(G X).trace=X.trace) (X : C) :
    (amplifiedEndo G X).trace=X.trace := by
  rw [←link_input_marginal_trace,amplifiedEndo_marginal G h,link_input_marginal_trace]

theorem spectral_ref_marginal_psd (X : C) (p : X.PosSemidef) :
    (marginalL X).PosSemidef := by
  have e : marginalL X=∑ a : A,X.submatrix (fun r => (r,a)) (fun r => (r,a)) := by
    ext r s
    simp [marginalL,Matrix.sum_apply]
  rw [e]
  exact psd_finite_sum_actual _ _ (fun a _ => p.submatrix _)

theorem amplifiedEndo_depolarizing_exact (X : C) :
    amplifiedEndo depolarizeMap X=marginalL X⊗ₖ(((Fintype.card A:ℂ)⁻¹)•(1:M)) := by
  ext i j
  change depolarizeMap (Matrix.of (fun a a' => X (i.1,a) (j.1,a'))) i.2 j.2=_
  simp [depolarizeMap_apply,marginalL,Matrix.trace,Matrix.diag_apply,Matrix.kronecker_apply,
    Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm]

theorem amplifiedEndo_mix (G : L) (u : ℝ) (X : C) :
    amplifiedEndo (mixDepolarize G u) X=(u:ℂ)•amplifiedEndo G X+
      ((1-u:ℝ):ℂ)•amplifiedEndo (depolarizeMap:L) X := by
  ext i j
  rfl

theorem complete_reference_entropy_unital (G : L) (cg : (J G).PosSemidef) (ug : G 1=1)
    (tg : ∀ X,(G X).trace=X.trace) (X : C) (xp : X.PosSemidef) :
    vonNeumannSpectral X xp.1≤vonNeumannSpectral (amplifiedEndo G X) (amplifiedEndo_pos G cg X xp).1 :=
  spectral_entropy_unital_CP _ (amplifiedEndo_pos G cg) (amplifiedEndo_unital G ug)
    (amplifiedEndo_trace G tg) X xp

#print axioms complete_reference_entropy_unital
#print axioms amplifiedEndo_depolarizing_exact
end
end LeanSuite.PPTSlot
