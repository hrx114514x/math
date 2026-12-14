import Suite.PPTV23ReversibleDiagonalIndependence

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

theorem reversible_generator_power_diagonal_local (q : I→I→ℝ) (G : I→I→Local)
    (D : ℝ) (X Y : M) (h : ∀ j,B X j=B Y j) (n : ℕ) (i : I) :
    B (mapPower0 (reversibleJumpGenerator q G D) n X) i =
    B (mapPower0 (reversibleJumpGenerator q G D) n Y) i := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    simp only [mapPower0,LinearMap.comp_apply,reversible_generator_diagonal,ih]

theorem reversible_diagonal_local (q : I→I→ℝ) (G : I→I→Local)
    (D t : ℝ) (X Y : M) (h : ∀ j,B X j=B Y j) (i : I) :
    B (expGenerator (reversibleJumpGenerator q G D) t X) i =
    B (expGenerator (reversibleJumpGenerator q G D) t Y) i := by
  ext a b
  let obs : M→ₗ[ℂ]ℂ := LinearMap.proj (⟨i,b⟩ : V) ∘ₗ LinearMap.proj (⟨i,a⟩ : V)
  let W (Z : M) := obs.comp (choiApplyObs Z)
  have hc (Z : M) : Continuous (W Z:C→ℂ) := LinearMap.continuous_of_finiteDimensional _
  have hh (Z : M) := (expGenerator_choi_HasSum (reversibleJumpGenerator q G D) t).map
    ((W Z).restrictScalars ℝ) (hc Z)
  have form (Z : M) (F : E) : W Z (J F)= B (F Z) i a b := by simp [W,obs,choiApplyObs_eval]; rfl
  have eq (Z : M) : (fun n => W Z ((t^n/(n.factorial:ℝ))•J (mapPower0 (reversibleJumpGenerator q G D) n))) =
      fun n => (t^n/(n.factorial:ℝ)) • (B (mapPower0 (reversibleJumpGenerator q G D) n Z) i a b) := by
    funext n
    change ((W Z).restrictScalars ℝ) (_•J (mapPower0 (reversibleJumpGenerator q G D) n))=_
    rw [map_smul]
    change _ • W Z (J (mapPower0 (reversibleJumpGenerator q G D) n)) = _
    rw [form]
  have hsum (Z : M) (hd : ∀ j,B Z j=B Y j) : HasSum
      (fun n => (t^n/(n.factorial:ℝ)) • (B (mapPower0 (reversibleJumpGenerator q G D) n Y) i a b))
      (B (expGenerator (reversibleJumpGenerator q G D) t Z) i a b) := by
    have z := hh Z
    change HasSum (fun n => W Z ((t^n/(n.factorial:ℝ))•J (mapPower0 (reversibleJumpGenerator q G D) n)))
      (W Z (J (expGenerator (reversibleJumpGenerator q G D) t))) at z
    rw [eq,form] at z
    simpa only [reversible_generator_power_diagonal_local q G D Z Y hd] using z
  exact (hsum X h).unique (hsum Y (fun _ => rfl))

#print axioms reversible_diagonal_local
end
end LeanSuite.PPTSlot
