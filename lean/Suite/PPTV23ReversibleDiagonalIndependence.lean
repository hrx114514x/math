import Suite.PPTV23ReversibleExponentPath

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (V×V) (V×V) ℂ
local notation "J" => PPTChoi.choi
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ
local notation "B" => diagonalMatrixBlock (fun _ : I => A)

theorem reversible_generator_diagonal (q : I→I→ℝ) (G : I→I→Local)
    (D : ℝ) (X : M) (i : I) :
    B (reversibleJumpGenerator q G D X) i =
      (∑ j,(q j i:ℂ)•G j i (B X j)) - (sourceExitRate q i:ℂ)•B X i := by
  have hj : B (sourceWeightedJumps q G X) i = ∑ j,(q j i:ℂ)•G j i (B X j) :=
    diagonal_assembled (fun _ : I => A) (fun j k => (q j k:ℂ)•G j k) X i
  ext a b
  have h := congrArg (fun Y : Matrix A A ℂ => Y a b) hj
  change sourceWeightedJumps q G X ⟨i,a⟩ ⟨i,b⟩=_ at h
  simp only [diagonalMatrixBlock,Matrix.submatrix_apply,Matrix.of_apply,reversibleJumpGenerator,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,Matrix.smul_apply,Matrix.add_apply,
    Matrix.sub_apply,smul_eq_mul,sourceBlockDephase_entry,if_true,sourceLoss,
    LinearMap.coe_mk,AddHom.coe_mk]
  rw [h]
  have id : (sourceExitRate q i+sourceExitRate q i)/2=sourceExitRate q i := by ring
  rw [id]
  simp only [diagonalMatrixBlock]
  ring

theorem reversible_generator_power_diagonal_independent (q : I→I→ℝ) (G : I→I→Local)
    (D D' : ℝ) (X : M) (n : ℕ) (i : I) :
    B (mapPower0 (reversibleJumpGenerator q G D) n X) i =
    B (mapPower0 (reversibleJumpGenerator q G D') n X) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [mapPower0,LinearMap.comp_apply,reversible_generator_diagonal,ih]

theorem reversible_diagonal_independent (q : I→I→ℝ) (G : I→I→Local)
    (D D' t : ℝ) (X : M) (i : I) :
    B (expGenerator (reversibleJumpGenerator q G D) t X) i =
    B (expGenerator (reversibleJumpGenerator q G D') t X) i := by
  ext a b
  let obs : M→ₗ[ℂ]ℂ := LinearMap.proj (⟨i,b⟩ : V) ∘ₗ LinearMap.proj (⟨i,a⟩ : V)
  let W := obs.comp (choiApplyObs X)
  have hc : Continuous (W:C→ℂ) := LinearMap.continuous_of_finiteDimensional _
  have hh (d : ℝ) := (expGenerator_choi_HasSum (reversibleJumpGenerator q G d) t).map
    (W.restrictScalars ℝ) hc
  have form (F : E) : W (J F)= B (F X) i a b := by simp [W,obs,choiApplyObs_eval]; rfl
  have eq (d : ℝ) : (fun n => W ((t^n/(n.factorial:ℝ))•J (mapPower0 (reversibleJumpGenerator q G d) n))) =
      fun n => (t^n/(n.factorial:ℝ)) • (B (mapPower0 (reversibleJumpGenerator q G d) n X) i a b) := by
    funext n
    change (W.restrictScalars ℝ) (_•J (mapPower0 (reversibleJumpGenerator q G d) n))=_
    rw [map_smul]
    change _ • W (J (mapPower0 (reversibleJumpGenerator q G d) n)) = _
    rw [form]
  have hsum (d : ℝ) : HasSum
      (fun n => (t^n/(n.factorial:ℝ)) • (B (mapPower0 (reversibleJumpGenerator q G D') n X) i a b))
      (B (expGenerator (reversibleJumpGenerator q G d) t X) i a b) := by
    have z := hh d
    change HasSum (fun n => W ((t^n/(n.factorial:ℝ))•J (mapPower0 (reversibleJumpGenerator q G d) n)))
      (W (J (expGenerator (reversibleJumpGenerator q G d) t))) at z
    rw [eq,form] at z
    simpa only [reversible_generator_power_diagonal_independent q G d D'] using z
  exact (hsum D).unique (hsum D')

#print axioms reversible_diagonal_independent
end
end LeanSuite.PPTSlot
