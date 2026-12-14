import Suite.PPTProductZerosOrientationTransverse

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 4000000
local notation "F" => QuadraticSeedFamily (Fin 3)

private theorem three_base_pair_coordinates (d : Fin 3→ℝ) (i j : Fin 3) (h : i≤j) :
    let Y := seedHzeroLabeledLift d 0 (Sym2.mk (i,j)) (d 0:ℂ)
    (Y.2.1,Y.2.2.1) = if i=j then (-2*(d i:ℂ)^2,(d i:ℂ))
      else ((d i:ℂ)*d j,-((d i:ℂ)+d j)) := by
  have l : seedSymInf (Sym2.mk (i,j)) = i := by change min i j = i; exact min_eq_left h
  have r : seedSymSup (Sym2.mk (i,j)) = j := by change max i j = j; exact max_eq_right h
  simp only [seedHzeroLabeledLift,l,r,seed_hzero_base_update_identity]
  split_ifs <;> push_cast <;> congr 1 <;> ring


theorem three_base_label_coordinates (i : Fin 6) :
    ((seedTripleBase (quadraticPencilLabel i)).2.1,
     (seedTripleBase (quadraticPencilLabel i)).2.2.1) =
    (![(-2,1),(-8,2),(-32,4),(2,-3),(4,-5),(8,-6)] : Fin 6 → ℂ × ℂ) i := by
  fin_cases i
  · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((0:Fin 3),0))
        (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
        (Sym2.mk ((0:Fin 3),0)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((-2:ℂ),(1:ℂ))
    exact (three_base_pair_coordinates quadraticPencilRate 0 0 (by decide)).trans (by
      norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
        show quadraticPencilRate 2 = 4 from rfl])
  · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((1:Fin 3),1))
        (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
        (Sym2.mk ((1:Fin 3),1)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((-8:ℂ),(2:ℂ))
    exact (three_base_pair_coordinates quadraticPencilRate 1 1 (by decide)).trans (by
      norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
        show quadraticPencilRate 2 = 4 from rfl])
  · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((2:Fin 3),2))
        (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
        (Sym2.mk ((2:Fin 3),2)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((-32:ℂ),(4:ℂ))
    exact (three_base_pair_coordinates quadraticPencilRate 2 2 (by decide)).trans (by
      norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
        show quadraticPencilRate 2 = 4 from rfl])
  · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((0:Fin 3),1))
        (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
        (Sym2.mk ((0:Fin 3),1)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((2:ℂ),(-3:ℂ))
    exact (three_base_pair_coordinates quadraticPencilRate 0 1 (by decide)).trans (by
      norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
        show quadraticPencilRate 2 = 4 from rfl, show (0:Fin 3) ≠ 1 by decide])
  · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((0:Fin 3),2))
        (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
        (Sym2.mk ((0:Fin 3),2)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((4:ℂ),(-5:ℂ))
    exact (three_base_pair_coordinates quadraticPencilRate 0 2 (by decide)).trans (by
      norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
        show quadraticPencilRate 2 = 4 from rfl, show (0:Fin 3) ≠ 2 by decide])
  · change ((seedHzeroLabeledLift quadraticPencilRate 0 (Sym2.mk ((1:Fin 3),2))
        (quadraticPencilRate 0:ℂ)).2.1, (seedHzeroLabeledLift quadraticPencilRate 0
        (Sym2.mk ((1:Fin 3),2)) (quadraticPencilRate 0:ℂ)).2.2.1) = ((8:ℂ),(-6:ℂ))
    exact (three_base_pair_coordinates quadraticPencilRate 1 2 (by decide)).trans (by
      norm_num [show quadraticPencilRate 0 = 1 from rfl, show quadraticPencilRate 1 = 2 from rfl,
        show quadraticPencilRate 2 = 4 from rfl, show (1:Fin 3) ≠ 2 by decide])


def seedThreePoint (Z : F) (i : Fin 6) : ℂ × ℂ :=
  ((Z (quadraticPencilLabel i)).2.1,(Z (quadraticPencilLabel i)).2.2.1)

def seedThreeTriangle (Z : F) (i j k : Fin 6) : ℂ :=
  let p := seedThreePoint Z i
  let q := seedThreePoint Z j
  let r := seedThreePoint Z k
  (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)

def seedThreeZeroTriple (i j k : Fin 6) : Prop :=
  (i=0 ∧ j=3 ∧ k=4) ∨ (i=1 ∧ j=3 ∧ k=5) ∨ (i=2 ∧ j=4 ∧ k=5)

theorem three_base_zero_triples_exact (i j k : Fin 6) (ij : i<j) (jk : j<k) :
    seedThreeTriangle seedTripleBase i j k=0 ↔ seedThreeZeroTriple i j k := by
  unfold seedThreeTriangle
  change ((seedThreePoint seedTripleBase j).1-(seedThreePoint seedTripleBase i).1)*
    ((seedThreePoint seedTripleBase k).2-(seedThreePoint seedTripleBase i).2) -
    ((seedThreePoint seedTripleBase k).1-(seedThreePoint seedTripleBase i).1)*
    ((seedThreePoint seedTripleBase j).2-(seedThreePoint seedTripleBase i).2)=0 ↔ _
  unfold seedThreePoint
  change let p := ((seedTripleBase (quadraticPencilLabel i)).2.1,
      (seedTripleBase (quadraticPencilLabel i)).2.2.1)
    let q := ((seedTripleBase (quadraticPencilLabel j)).2.1,
      (seedTripleBase (quadraticPencilLabel j)).2.2.1)
    let r := ((seedTripleBase (quadraticPencilLabel k)).2.1,
      (seedTripleBase (quadraticPencilLabel k)).2.2.1)
    (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)=0 ↔ seedThreeZeroTriple i j k
  rw [three_base_label_coordinates i,three_base_label_coordinates j,three_base_label_coordinates k]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals simp only [Fin.lt_def] at ij jk
  all_goals first | omega | norm_num [seedThreeZeroTriple,Matrix.cons_val_succ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,
    Function.comp_apply,Fin.succ_zero_eq_one,Fin.isValue]
  all_goals decide

#print axioms three_base_zero_triples_exact
end
end LeanSuite.PPTSlot
