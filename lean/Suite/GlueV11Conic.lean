import Suite.GlueV10Theorem
import Suite.GlueV11Perturb

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "M₀" => M A₁ A₂ B₁ B₂

/-- Extremality in the ambient complex PPT cone, without invoking a
support characterization in its definition. -/
def coneExtreme (X : M₀) : Prop :=
  ∀ Y Z : M₀, Y+Z=X → Y.PosSemidef → Z.PosSemidef →
    (aft Y).PosSemidef → (aft Z).PosSemidef →
    ∃ r : ℝ, 0 ≤ r ∧ Y = (r:ℂ) • X

theorem rigid_of_coneExtreme {X : M₀}
    (hX : X.PosSemidef) (hTX : (aft X).PosSemidef) (h : coneExtreme X) :
    rigid X := by
  classical
  intro Z hZ h0 h1
  obtain ⟨ε,ep,E⟩ := psd_small_supported_perturbation hX hZ ((column_support_iff _ _).mp h0)
  obtain ⟨δ,dp,D⟩ := psd_small_supported_perturbation hTX (aft_herm hZ)
    ((column_support_iff _ _).mp h1)
  let t := min ε δ
  have tp : 0 < t := lt_min ep dp
  have t1 : |t| ≤ ε := by rw [abs_of_pos tp]; exact min_le_left _ _
  have t2 : |t| ≤ δ := by rw [abs_of_pos tp]; exact min_le_right _ _
  let Y := ((1/2:ℝ):ℂ) • (X+(t:ℂ)•Z)
  let W := ((1/2:ℝ):ℂ) • (X+((-t:ℝ):ℂ)•Z)
  have A : Y.PosSemidef := real_smul_psd (1/2) (by norm_num) (E t t1)
  have B : W.PosSemidef := real_smul_psd (1/2) (by norm_num) (E (-t) (by simpa using t1))
  have C : (aft Y).PosSemidef := by
    dsimp only [Y]
    rw [aft_smul,aft_add,aft_smul]
    exact real_smul_psd (1/2) (by norm_num) (D t t2)
  have F : (aft W).PosSemidef := by
    dsimp only [W]
    rw [aft_smul,aft_add,aft_smul]
    exact real_smul_psd (1/2) (by norm_num) (D (-t) (by simpa using t2))
  have sum : Y+W=X := by
    dsimp only [Y,W]
    rw [← smul_add]
    have ee : X+(t:ℂ)•Z+(X+((-t:ℝ):ℂ)•Z)=X+X := by
      push_cast
      rw [neg_smul]
      abel
    rw [ee,← two_smul ℂ X,smul_smul]
    norm_num
  obtain ⟨r,_,hr⟩ := h Y W sum A B C F
  have q : (t:ℂ) • Z = ((2*r-1:ℝ):ℂ) • X := by
    calc
      _ = (2:ℂ) • Y-X := by
        dsimp only [Y]
        rw [smul_smul]
        push_cast
        norm_num
      _ = _ := by
        rw [hr,smul_smul]
        push_cast
        rw [sub_smul,one_smul]
  have tn : (t:ℂ) ≠ 0 := by exact_mod_cast tp.ne'
  refine ⟨(((2*r-1)/t : ℝ):ℂ),Complex.conj_ofReal _,?_⟩
  calc
    Z = (t:ℂ)⁻¹ • ((t:ℂ) • Z) := by rw [smul_smul,inv_mul_cancel₀ tn,one_smul]
    _ = _ := by rw [q,smul_smul]; push_cast; congr 1; rw [div_eq_mul_inv,mul_comm]

/-- The support characterization in the manuscript follows from genuine
cone extremality and conversely, over the *full* complex ambient cone. -/
theorem support_rigidity_iff_cone_extreme {X : M₀}
    (hX : X.PosSemidef) (hTX : (aft X).PosSemidef) (hn : X ≠ 0) :
    rigid X ↔ coneExtreme X :=
  ⟨fun h => cone_of_rigid h hX hn, rigid_of_coneExtreme hX hTX⟩

#print axioms support_rigidity_iff_cone_extreme
end LeanSuite.GlueV10
