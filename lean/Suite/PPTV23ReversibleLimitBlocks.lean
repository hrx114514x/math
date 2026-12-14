import Suite.PPTV23ReversibleDiagonalLocality
import Suite.PPTV23ReversibleFiniteDephasePPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "V" => (Σ _ : I,A)
local notation "M" => Matrix V V ℂ
local notation "C" => Matrix (V×V) (V×V) ℂ
local notation "J" => PPTChoi.choi
local notation "Local" => Matrix A A ℂ→ₗ[ℂ]Matrix A A ℂ
local notation "H" => (fun _ : I => A)
local notation "B" => diagonalMatrixBlock H
set_option maxHeartbeats 1000000

def reversibleReadout (q : I→I→ℝ) (G : I→I→Local) (d t : ℝ) (i j : I) : Local :=
  mapFromChoi ((J (expGenerator (reversibleJumpGenerator q G d) t)).submatrix
      (pairBlockEmbed H i j) (pairBlockEmbed H i j))

theorem reversibleReadout_dephase_independent (q : I→I→ℝ) (G : I→I→Local)
    (d d' t : ℝ) (i j : I) : reversibleReadout q G d t i j=reversibleReadout q G d' t i j := by
  apply congrArg mapFromChoi
  ext p r
  change (expGenerator (reversibleJumpGenerator q G d) t (Matrix.stdBasisMatrix (⟨i,p.1⟩:V) ⟨i,r.1⟩ 1)) ⟨j,p.2⟩ ⟨j,r.2⟩ = _
  exact congrArg (fun X : Matrix A A ℂ => X p.2 r.2)
    (reversible_diagonal_independent q G d d' t (Matrix.stdBasisMatrix (⟨i,p.1⟩:V) ⟨i,r.1⟩ 1) j)

theorem reversible_fullyDephasedChoi_assembled (q : I→I→ℝ) (G : I→I→Local) (t : ℝ) :
    fullyDephasedChoi q G t=J (assembledBlockLinearMap H (reversibleReadout q G 0 t)) := by
  ext p r
  by_cases h : p.1.1=r.1.1 ∧ p.2.1=r.2.1
  · rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩
    rcases r with ⟨⟨i',a'⟩,⟨j',b'⟩⟩
    obtain ⟨rfl,rfl⟩ := h
    have k := assembled_choi_inside H (reversibleReadout q G 0 t) i j (a,b) (a',b')
    simp only [reversibleReadout,choi_mapFromChoi,Matrix.submatrix_apply] at k
    simpa only [fullyDephasedChoi,if_pos rfl] using k.symm
  · rw [assembled_choi_outside H _ p r (not_and_or.mp h)]
    by_cases hh : p.2.1=r.2.1
    · have hi : p.1.1 ≠ r.1.1 := fun e => h ⟨e,hh⟩
      rcases p with ⟨u,⟨i,a⟩⟩
      rcases r with ⟨v,⟨j,b⟩⟩
      change i=j at hh
      subst j
      simp only [fullyDephasedChoi,if_pos rfl]
      change expGenerator (reversibleJumpGenerator q G 0) t (Matrix.stdBasisMatrix u v 1)
        ⟨i,a⟩ ⟨i,b⟩=0
      have zz (k : I) : B (Matrix.stdBasisMatrix u v (1:ℂ)) k=B 0 k := by
        ext x y
        have n : ¬(u=(⟨k,x⟩:V) ∧ v=(⟨k,y⟩:V)) := by
          intro e
          have a : u.1=k := congrArg (fun w : V => w.1) e.1
          have b : v.1=k := congrArg (fun w : V => w.1) e.2
          exact hi (a.trans b.symm)
        simp [diagonalMatrixBlock, Matrix.stdBasisMatrix, n]
      have hh := congrArg (fun X : Matrix A A ℂ => X a b)
        (reversible_diagonal_local q G 0 t (Matrix.stdBasisMatrix u v 1) 0 zz i)
      simpa [diagonalMatrixBlock] using hh
    · simp [fullyDephasedChoi,hh]

#print axioms reversible_fullyDephasedChoi_assembled
end
end LeanSuite.PPTSlot
