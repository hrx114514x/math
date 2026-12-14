import Suite.PPTV24GrowingSeedActualFullSpark

namespace LeanSuite.PPTSlot
open Matrix Filter
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev QuadraticSeedLift (B : Type) := ℂ × ℂ × ℂ × (B → ℂ)
abbrev QuadraticSeedFamily (B : Type) [DecidableEq B] := Sym2 B → QuadraticSeedLift B

def quadraticPencilRate (i : Fin 3) : ℝ := ![1,2,4] i

def quadraticPencilLabel (j : Fin 6) : Sym2 (Fin 3) :=
  ![Sym2.mk (0,0),Sym2.mk (1,1),Sym2.mk (2,2),
    Sym2.mk (0,1),Sym2.mk (0,2),Sym2.mk (1,2)] j

def pencilQuadraticCoordinate (a t : ℂ) : Fin 6 → ℂ :=
  ![1,a,t,a^2,a*t,t^2]

def pencilQuadraticEval (Y : QuadraticSeedFamily (Fin 3)) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of (fun i j => pencilQuadraticCoordinate
    (Y (quadraticPencilLabel i)).2.1 (Y (quadraticPencilLabel i)).2.2.1 j)

def pencilQuadraticDet (Y : QuadraticSeedFamily (Fin 3)) : ℂ :=
  (pencilQuadraticEval Y).det

theorem pencil_quadratic_det_analytic (Y : QuadraticSeedFamily (Fin 3)) :
    AnalyticAt ℂ pencilQuadraticDet Y := by
  apply seed_analyticAt_matrix_determinant
  intro i j
  let p : QuadraticSeedFamily (Fin 3) →L[ℂ] QuadraticSeedLift (Fin 3) :=
    ContinuousLinearMap.proj (quadraticPencilLabel i)
  let a : QuadraticSeedFamily (Fin 3) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp p)
  let t : QuadraticSeedFamily (Fin 3) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp p))
  fin_cases j
  · exact analyticAt_const
  · exact a.analyticAt Y
  · exact t.analyticAt Y
  · exact (a.analyticAt Y).pow 2
  · exact (a.analyticAt Y).mul (t.analyticAt Y)
  · exact (t.analyticAt Y).pow 2

private def quadraticPencilLiteral : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1,-2,1,4,-2,1;1,-8,2,64,-16,4;1,-32,4,1024,-128,16;
    1,2,-3,4,-6,9;1,4,-5,16,-20,25;1,8,-6,64,-48,36]

private theorem base_pair_coordinates (d : Fin 3→ℝ) (i j : Fin 3) (h : i≤j) :
    let Y := seedHzeroLabeledLift d 0 (Sym2.mk (i,j)) (d 0:ℂ)
    (Y.2.1,Y.2.2.1) = if i=j then (-2*(d i:ℂ)^2,(d i:ℂ))
      else ((d i:ℂ)*d j,-((d i:ℂ)+d j)) := by
  have l : seedSymInf (Sym2.mk (i,j)) = i := by change min i j = i; exact min_eq_left h
  have r : seedSymSup (Sym2.mk (i,j)) = j := by change max i j = j; exact max_eq_right h
  simp only [seedHzeroLabeledLift,l,r,seed_hzero_base_update_identity]
  split_ifs <;> push_cast <;> congr 1 <;> ring

theorem pencil_quadratic_actual_base_det :
    pencilQuadraticDet (fun q => seedHzeroLabeledLift quadraticPencilRate
      (0:Fin 3) q (quadraticPencilRate 0:ℂ)) ≠ 0 := by
  unfold pencilQuadraticDet
  have e : pencilQuadraticEval (fun q => seedHzeroLabeledLift quadraticPencilRate
      (0:Fin 3) q (quadraticPencilRate 0:ℂ)) = quadraticPencilLiteral := by
    have z (i : Fin 6) :
        ((seedHzeroLabeledLift quadraticPencilRate 0 (quadraticPencilLabel i)
            (quadraticPencilRate 0:ℂ)).2.1,
         (seedHzeroLabeledLift quadraticPencilRate 0 (quadraticPencilLabel i)
            (quadraticPencilRate 0:ℂ)).2.2.1) =
        (![(-2,1),(-8,2),(-32,4),(2,-3),(4,-5),(8,-6)] : Fin 6 → ℂ × ℂ) i := by
      fin_cases i
      · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((0:Fin 3),0))
            (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
            (Sym2.mk ((0:Fin 3),0)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((-2:ℂ),(1:ℂ))
        exact (base_pair_coordinates quadraticPencilRate 0 0 (by decide)).trans (by
          norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
            show quadraticPencilRate 2 = 4 from rfl])
      · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((1:Fin 3),1))
            (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
            (Sym2.mk ((1:Fin 3),1)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((-8:ℂ),(2:ℂ))
        exact (base_pair_coordinates quadraticPencilRate 1 1 (by decide)).trans (by
          norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
            show quadraticPencilRate 2 = 4 from rfl])
      · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((2:Fin 3),2))
            (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
            (Sym2.mk ((2:Fin 3),2)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((-32:ℂ),(4:ℂ))
        exact (base_pair_coordinates quadraticPencilRate 2 2 (by decide)).trans (by
          norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
            show quadraticPencilRate 2 = 4 from rfl])
      · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((0:Fin 3),1))
            (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
            (Sym2.mk ((0:Fin 3),1)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((2:ℂ),(-3:ℂ))
        exact (base_pair_coordinates quadraticPencilRate 0 1 (by decide)).trans (by
          norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
            show quadraticPencilRate 2 = 4 from rfl, show (0:Fin 3) ≠ 1 by decide])
      · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((0:Fin 3),2))
            (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
            (Sym2.mk ((0:Fin 3),2)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((4:ℂ),(-5:ℂ))
        exact (base_pair_coordinates quadraticPencilRate 0 2 (by decide)).trans (by
          norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
            show quadraticPencilRate 2 = 4 from rfl, show (0:Fin 3) ≠ 2 by decide])
      · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((1:Fin 3),2))
            (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
            (Sym2.mk ((1:Fin 3),2)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((8:ℂ),(-6:ℂ))
        exact (base_pair_coordinates quadraticPencilRate 1 2 (by decide)).trans (by
          norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
            show quadraticPencilRate 2 = 4 from rfl, show (1:Fin 3) ≠ 2 by decide])
    ext i j
    have za : (seedHzeroLabeledLift quadraticPencilRate 0 (quadraticPencilLabel i)
        (quadraticPencilRate 0:ℂ)).2.1 = ((![(-2,1),(-8,2),(-32,4),(2,-3),(4,-5),(8,-6)] : Fin 6 → ℂ × ℂ) i).1 :=
      congrArg Prod.fst (z i)
    have zt : (seedHzeroLabeledLift quadraticPencilRate 0 (quadraticPencilLabel i)
        (quadraticPencilRate 0:ℂ)).2.2.1 = ((![(-2,1),(-8,2),(-32,4),(2,-3),(4,-5),(8,-6)] : Fin 6 → ℂ × ℂ) i).2 :=
      congrArg Prod.snd (z i)
    change pencilQuadraticCoordinate (seedHzeroLabeledLift quadraticPencilRate 0 (quadraticPencilLabel i)
      (quadraticPencilRate 0:ℂ)).2.1 (seedHzeroLabeledLift quadraticPencilRate 0 (quadraticPencilLabel i)
      (quadraticPencilRate 0:ℂ)).2.2.1 j = _
    rw [za,zt]
    fin_cases i <;> fin_cases j <;>
      norm_num [pencilQuadraticEval,pencilQuadraticCoordinate,quadraticPencilLiteral,
        quadraticPencilLabel,quadraticPencilRate,Fin.isValue]

  rw [e]
  let N : Matrix (Fin 6) (Fin 6) ℂ := !![-2764800,622080,-23040,-1658880,921600,-207360;
    -864000,660960,-28800,311040,115200,-194400;
    -2073600,777600,-34560,2073600,-691200,-51840;
    -43200,38880,-5760,25920,-28800,12960;
    -259200,194400,-17280,259200,-345600,168480;
    -345600,155520,-11520,622080,-576000,155520]
  have prod : quadraticPencilLiteral * N = (-3110400:ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quadraticPencilLiteral,N,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
        Matrix.cons_val_succ,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    all_goals first | rfl | decide | norm_num
  intro obl
  have eq := congrArg Matrix.det prod
  rw [Matrix.det_mul,obl,zero_mul,Matrix.det_smul,Matrix.det_one] at eq
  norm_num at eq

#print axioms pencil_quadratic_actual_base_det
#print axioms pencil_quadratic_det_analytic
end
end LeanSuite.PPTSlot
