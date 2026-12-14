import Suite.PPTV23ReversibleTransitionRecurrence

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "C" => Matrix (V×V) (V×V) ℂ
local notation "U" => Matrix (A×A) (A×A) ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ
local notation "H" => (fun _ : I => A)
local notation "B" => diagonalMatrixBlock H
local notation "J" => PPTChoi.choi
set_option maxHeartbeats 700000

def stepPathBlocks (F : I→I→Local) : ℕ→I→I→Local
  | 0, i, j => if i=j then LinearMap.id else 0
  | n+1, i, j => ∑ k,(F k j).comp (stepPathBlocks F n i k)

theorem uniformized_path_entries (q : I→I→ℝ) (G : I→I→Local) (d c : ℝ)
    (i j : I) (a b : A) (n : ℕ) :
    let T := uniformizedMap (reversibleJumpGenerator q G d) c
    B (mapPower0 T n (Matrix.stdBasisMatrix (⟨i,a⟩:V) ⟨i,b⟩ 1)) j =
    stepPathBlocks (uniformizedBlocks q G c) n i j (Matrix.stdBasisMatrix a b 1) := by
  induction n generalizing j with
  | zero =>
    by_cases h : i=j
    · subst j
      ext x y
      simp [stepPathBlocks,mapPower0,diagonalMatrixBlock,Matrix.stdBasisMatrix]
    · ext x y
      simp [stepPathBlocks,mapPower0,diagonalMatrixBlock,Matrix.stdBasisMatrix,h]
  | succ n ih =>
    dsimp only
    rw [uniformized_power_diagonal_succ]
    simp [stepPathBlocks,LinearMap.sum_apply,ih]

def readoutChoiLinear (i j : I) : C→ₗ[ℂ]U where
  toFun X := X.submatrix (pairBlockEmbed H i j) (pairBlockEmbed H i j)
  map_add' X Y := rfl
  map_smul' c X := rfl

theorem reversibleReadout_actual_path_series (q : I→I→ℝ) (G : I→I→Local)
    (d c t : ℝ) (hc : c≠0) (i j : I) :
    HasSum (fun n : ℕ => poissonWeight (c*t) n • J (stepPathBlocks (uniformizedBlocks q G c) n i j))
      (J (reversibleReadout q G d t i j)) := by
  let R := readoutChoiLinear (A:=A) i j
  have z := (exponential_uniformized_choi_HasSum (reversibleJumpGenerator q G d) c t hc).map
    (R.restrictScalars ℝ) (LinearMap.continuous_of_finiteDimensional R)
  have term (n : ℕ) : R (J (mapPower0 (uniformizedMap (reversibleJumpGenerator q G d) c) n)) =
      J (stepPathBlocks (uniformizedBlocks q G c) n i j) := by
    ext p r
    exact congrArg (fun X : Matrix A A ℂ => X p.2 r.2)
      (uniformized_path_entries q G d c i j p.1 r.1 n)
  have term2 : (fun n : ℕ => R (poissonWeight (c*t) n • J
      (mapPower0 (uniformizedMap (reversibleJumpGenerator q G d) c) n))) =
      (fun n : ℕ => poissonWeight (c*t) n • J (stepPathBlocks (uniformizedBlocks q G c) n i j)) := by
    funext n
    change (R.restrictScalars ℝ) (_•_) = _
    rw [map_smul]
    change _•R (J _) = _
    rw [term]
  change HasSum (fun n : ℕ => R (poissonWeight (c*t) n • J
    (mapPower0 (uniformizedMap (reversibleJumpGenerator q G d) c) n)))
    (R (J (expGenerator (reversibleJumpGenerator q G d) t))) at z
  rw [term2] at z
  rw [reversibleReadout,choi_mapFromChoi]
  exact z

#print axioms reversibleReadout_actual_path_series
end
end LeanSuite.PPTSlot
