import Suite.PPTProductZerosMonomialTransport
import Suite.PPTProductZerosQuadraticBase

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
variable {B : Type} [Fintype B] [LinearOrder B]

def pencilQuadraticExponents : Fin 6 → ℕ × ℕ :=
  ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]

theorem pencil_quadratic_eval_is_monomial_det (Y : QuadraticSeedFamily (Fin 3)) :
    seedFamilyMonomialDet pencilQuadraticExponents quadraticPencilLabel Y = pencilQuadraticDet Y := by
  unfold seedFamilyMonomialDet pencilQuadraticDet
  rw [←Matrix.det_transpose (pencilQuadraticEval Y)]
  congr 1
  ext i j
  fin_cases i <;>
    simp [pencilQuadraticEval,pencilQuadraticCoordinate,pencilQuadraticExponents,Matrix.cons_val_succ,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]

theorem quadraticPencilLabel_injective : Function.Injective quadraticPencilLabel := by
  intro i j e
  by_contra ne
  let Z : QuadraticSeedFamily (Fin 3) := fun q =>
    seedHzeroLabeledLift quadraticPencilRate 0 q (quadraticPencilRate 0:ℂ)
  have h : (pencilQuadraticEval Z).det = 0 := by
    apply Matrix.det_zero_of_row_eq ne
    funext k
    simp only [pencilQuadraticEval,Matrix.of_apply,e]
  have nz : (pencilQuadraticEval Z).det ≠ 0 := pencil_quadratic_actual_base_det
  exact nz h

def pencilQuadraticEmbeddedLabels (a : Fin 3 ↪o B) : Fin 6↪Sym2 B :=
  ⟨Sym2.map a ∘ quadraticPencilLabel,(Sym2.map.injective a.injective).comp quadraticPencilLabel_injective⟩

private theorem inf_map_pencil (a : Fin 3 ↪o B) (Q : Sym2 (Fin 3)) :
    seedSymInf (Sym2.map a Q) = a (seedSymInf Q) := by
  induction Q using Sym2.ind with
  | _ i j =>
    change min (a i) (a j)=a (min i j)
    exact (a.monotone.map_min).symm

private theorem sup_map_pencil (a : Fin 3 ↪o B) (Q : Sym2 (Fin 3)) :
    seedSymSup (Sym2.map a Q) = a (seedSymSup Q) := by
  induction Q using Sym2.ind with
  | _ i j =>
    change max (a i) (a j)=a (max i j)
    exact (a.monotone.map_max).symm

theorem pencil_quadratic_embedded_base_minor
    (d : B→ℝ) (i₀ : B) (a : Fin 3 ↪o B)
    (agree : ∀ i,d (a i)=quadraticPencilRate i) :
    seedFamilyMonomialDet pencilQuadraticExponents (pencilQuadraticEmbeddedLabels a)
      (fun Q=>seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)) ≠ 0 := by
  let Z : QuadraticSeedFamily (Fin 3) := fun q =>
    seedHzeroLabeledLift quadraticPencilRate 0 q (quadraticPencilRate 0:ℂ)
  have P (Q : Sym2 (Fin 3)) :
      let u := seedHzeroLabeledLift d i₀ (Sym2.map a Q) (d i₀:ℂ)
      (u.2.1,u.2.2.1) = ((Z Q).2.1,(Z Q).2.2.1) := by
    dsimp only [Z]
    simp only [seedHzeroLabeledLift,seed_hzero_base_update_identity,
      inf_map_pencil,sup_map_pencil,a.injective.eq_iff,agree]
    split_ifs <;> rfl
  have e : seedFamilyMonomialDet pencilQuadraticExponents (pencilQuadraticEmbeddedLabels a)
      (fun Q=>seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)) =
      seedFamilyMonomialDet pencilQuadraticExponents quadraticPencilLabel Z := by
    unfold seedFamilyMonomialDet
    congr 1
    ext i j
    have A := congrArg Prod.fst (P (quadraticPencilLabel j))
    have T := congrArg Prod.snd (P (quadraticPencilLabel j))
    dsimp only at A T
    change (seedHzeroLabeledLift d i₀ (Sym2.map a (quadraticPencilLabel j)) (d i₀:ℂ)).2.1 ^ _ *
      (seedHzeroLabeledLift d i₀ (Sym2.map a (quadraticPencilLabel j)) (d i₀:ℂ)).2.2.1 ^ _ =
      (Z (quadraticPencilLabel j)).2.1 ^ _ * (Z (quadraticPencilLabel j)).2.2.1 ^ _
    rw [A,T]
  rw [e,pencil_quadratic_eval_is_monomial_det]
  exact pencil_quadratic_actual_base_det

#print axioms pencil_quadratic_embedded_base_minor
end
end LeanSuite.PPTSlot
