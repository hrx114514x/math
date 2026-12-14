import Suite.GlueV10Rect
import Mathlib.Data.Matrix.Kronecker

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section coordinates
variable {J K J' K' : Type}

def localPT (X : Matrix (J × K) (J × K) ℂ) : Matrix (J × K) (J × K) ℂ :=
  fun x y => X (y.1,x.2) (x.1,y.2)

@[simp] theorem localPT_aft {A₁ A₂ B₁ B₂ : Type} (X : M A₁ A₂ B₁ B₂) :
    localPT X = aft X := rfl

private def crossSwap : ((J × K) × (J × K)) ≃ ((J × K) × (J × K)) where
  toFun x := ((x.2.1,x.1.2),(x.1.1,x.2.2))
  invFun x := ((x.2.1,x.1.2),(x.1.1,x.2.2))
  left_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl
  right_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl

variable [Fintype J] [Fintype K] [Fintype J'] [Fintype K']

noncomputable def localCongr (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (X : Matrix (J × K) (J × K) ℂ) : Matrix (J' × K') (J' × K') ℂ :=
  (A ⊗ₖ B) * X * (A ⊗ₖ B)ᴴ

theorem localCongr_expand (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (X : Matrix (J × K) (J × K) ℂ) (x y : J' × K') :
    localCongr A B X x y =
      ∑ q : (J × K) × (J × K),
        (A x.1 q.1.1 * B x.2 q.1.2) * X q.1 q.2 *
        star (A y.1 q.2.1 * B y.2 q.2.2) := by
  simp only [localCongr,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Partial transpose of a rectangular local congruence is exactly the
congruence of the partial transpose by the partially conjugated local
coordinates. No invertibility or real-entry premise is necessary. -/
theorem localPT_congr (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (X : Matrix (J × K) (J × K) ℂ) :
    localPT (localCongr A B X) = localCongr (A.map star) B (localPT X) := by
  ext x y
  unfold localPT
  rw [localCongr_expand,localCongr_expand]
  refine Fintype.sum_equiv (crossSwap : ((J × K) × (J × K)) ≃ _) _ _ ?_
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [crossSwap,Equiv.coe_fn_mk,Matrix.map_apply,star_mul',star_star]
  ring

theorem localCongr_psd (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    {X : Matrix (J × K) (J × K) ℂ} (hX : X.PosSemidef) :
    (localCongr A B X).PosSemidef :=
  hX.mul_mul_conjTranspose_same _

theorem localCongr_ppt (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    {X : Matrix (J × K) (J × K) ℂ} (hX : X.PosSemidef)
    (hXt : (localPT X).PosSemidef) :
    (localCongr A B X).PosSemidef ∧ (localPT (localCongr A B X)).PosSemidef := by
  refine ⟨localCongr_psd A B hX,?_⟩
  rw [localPT_congr]
  exact localCongr_psd _ _ hXt

theorem localCongr_comp {J'' K'' : Type} [Fintype J''] [Fintype K'']
    (A₂ : Matrix J'' J' ℂ) (B₂ : Matrix K'' K' ℂ)
    (A₁ : Matrix J' J ℂ) (B₁ : Matrix K' K ℂ)
    (X : Matrix (J × K) (J × K) ℂ) :
    localCongr A₂ B₂ (localCongr A₁ B₁ X) = localCongr (A₂*A₁) (B₂*B₁) X := by
  simp only [localCongr,Matrix.mul_kronecker_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem localCongr_id [DecidableEq J] [DecidableEq K]
    (X : Matrix (J × K) (J × K) ℂ) : localCongr 1 1 X = X := by
  rw [localCongr,Matrix.one_kronecker_one,Matrix.conjTranspose_one,one_mul,mul_one]

/-- With explicit inverse local changes, positivity of both orientations
is exactly preserved. -/
theorem localCongr_ppt_iff [DecidableEq J] [DecidableEq K]
    (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (Ai : Matrix J J' ℂ) (Bi : Matrix K K' ℂ) (hA : Ai*A=1) (hB : Bi*B=1)
    (X : Matrix (J × K) (J × K) ℂ) :
    ((localCongr A B X).PosSemidef ∧ (localPT (localCongr A B X)).PosSemidef) ↔
      (X.PosSemidef ∧ (localPT X).PosSemidef) := by
  constructor
  · rintro ⟨h1,h2⟩
    have h := localCongr_ppt Ai Bi h1 h2
    rwa [localCongr_comp,hA,hB,localCongr_id] at h
  · rintro ⟨h1,h2⟩
    exact localCongr_ppt A B h1 h2

#print axioms localPT_congr
end coordinates
end LeanSuite.GlueV10
