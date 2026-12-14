import Suite.PPTProductZerosPositiveQuadraticMinor

namespace LeanSuite.PPTSlot
open Filter Matrix
open scoped BigOperators Topology Matrix
noncomputable section
local instance : DecidableEq (Fin 3) := (inferInstance : LinearOrder (Fin 3)).toDecidableEq
set_option maxHeartbeats 1800000
local notation "E" => QuadraticSeedLift (Fin 3)
local notation "F" => QuadraticSeedFamily (Fin 3)
local notation "D" => (fun k : Fin 3 => (quadraticPencilRate k:ℂ))

def orientationPencilLabel (i : Fin 3) : Sym2 (Fin 3) :=
  Sym2.mk (0,i)

def seedTripleOrientation (Z : F) : ℂ :=
  let a (i : Fin 3) := (Z (orientationPencilLabel i)).2.1
  let t (i : Fin 3) := (Z (orientationPencilLabel i)).2.2.1
  (a 1-a 0)*(t 2-t 0)-(a 2-a 0)*(t 1-t 0)

def seedTripleOrientationSlope (Z : F) : ℂ :=
  let u (i : Fin 3) := (Z (orientationPencilLabel i)).2.2.2 1+(Z (orientationPencilLabel i)).2.2.2 2
  let t (i : Fin 3) := (Z (orientationPencilLabel i)).2.2.1
  (u 1-u 0)*(t 2-t 0)-(u 2-u 0)*(t 1-t 0)

theorem seed_triple_orientation_is_original_det (Z : F) :
    seedTripleOrientation Z = seedFamilyAliceDet orientationPencilLabel Z := by
  unfold seedTripleOrientation seedFamilyAliceDet
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,
    Matrix.cons_val_succ,Fin.succ_zero_eq_one,Function.comp_apply]
  ring

private theorem d_known : D = (![1,2,4] : Fin 3→ℂ) := by
  funext i
  fin_cases i
  · change (↑(quadraticPencilRate 0):ℂ)=1
    rw [show quadraticPencilRate 0=1 from rfl]
    norm_num
  · change (↑(quadraticPencilRate 1):ℂ)=2
    rw [show quadraticPencilRate 1=2 from rfl]
    norm_num
  · change (↑(quadraticPencilRate 2):ℂ)=4
    rw [show quadraticPencilRate 2=4 from rfl]
    norm_num

private theorem d_0 : (quadraticPencilRate (0:Fin 3):ℂ)=1 := congrFun d_known 0
private theorem d_1 : (quadraticPencilRate (1:Fin 3):ℂ)=2 := congrFun d_known 1
private theorem d_2 : (quadraticPencilRate (2:Fin 3):ℂ)=4 := congrFun d_known 2

theorem seed_triple_orientation_exact_factor (Z : F) (h : ℂ)
    (good : ∀ i, seedFullParameterChart D 0 (D,Z (orientationPencilLabel i))=(h,0,0,0)) :
    seedTripleOrientation Z = h * seedTripleOrientationSlope Z := by
  have eq (i : Fin 3) :
      (Z (orientationPencilLabel i)).2.1+(Z (orientationPencilLabel i)).2.2.1+1 =
        h*((Z (orientationPencilLabel i)).2.2.2 1+(Z (orientationPencilLabel i)).2.2.2 2) := by
    let p := Z (orientationPencilLabel i)
    have hp : p.1=h := congrArg Prod.fst (good i)
    have py : p.2.2.2 0=1 := sub_eq_zero.mp (congrArg (fun a : E=>a.2.1) (good i))
    have pt : (p.2.1+p.2.2.1*D 0+(D 0)^2)*p.2.2.2 0+
        p.1*(∑ j,seedComplexOff D D 0 j*p.2.2.2 j)=0 :=
      congrArg (fun a : E=>a.2.2.2 0) (good i)
    have o0 : seedComplexOff D D 0 0=0 := by simp [seedComplexOff]
    have o1 : seedComplexOff D D 0 1=-1 := by
      rw [seedComplexOff,if_neg (by decide : (0:Fin 3)≠1),d_0,d_1]
      norm_num
    have o2 : seedComplexOff D D 0 2=-1 := by
      rw [seedComplexOff,if_neg (by decide : (0:Fin 3)≠2),d_0,d_2]
      norm_num
    rw [hp,py,Fin.sum_univ_three,o0,o1,o2] at pt
    simp only [d_0] at pt
    change p.2.1+p.2.2.1+1=h*(p.2.2.2 1+p.2.2.2 2)
    linear_combination pt
  unfold seedTripleOrientation seedTripleOrientationSlope
  dsimp only
  linear_combination
    ((Z (orientationPencilLabel 2)).2.2.1-(Z (orientationPencilLabel 0)).2.2.1)*(eq 1-eq 0) -
    ((Z (orientationPencilLabel 1)).2.2.1-(Z (orientationPencilLabel 0)).2.2.1)*(eq 2-eq 0)

def seedTripleBase : F := fun Q =>
  seedHzeroLabeledLift quadraticPencilRate 0 Q (quadraticPencilRate 0:ℂ)

private theorem seed_triple_base_read (i : Fin 3) :
    let p := seedTripleBase (orientationPencilLabel i)
    (p.2.2.1,p.2.2.2) = if i=0 then (D 0,Pi.single 0 1)
      else let t := -(D 0+D i)
        (t,Pi.single 0 1+Pi.single i (-(t-D 0)/(t-D i))) := by
  have lo : seedSymInf (Sym2.mk ((0:Fin 3),i)) = 0 := by change min 0 i=0; simp
  have hi : seedSymSup (Sym2.mk ((0:Fin 3),i)) = i := by change max 0 i=i; simp
  by_cases he : i=0
  · subst i
    simp only [seedTripleBase,orientationPencilLabel,seedHzeroLabeledLift,
      lo,hi,seed_hzero_base_update_identity,if_true]
  · simp only [seedTripleBase,orientationPencilLabel,seedHzeroLabeledLift,
      lo,hi,seed_hzero_base_update_identity,if_neg he,if_neg (Ne.symm he)]

theorem seed_triple_orientation_exact_initial_slope :
    seedTripleOrientationSlope seedTripleBase = (32/15:ℂ) := by
  have h0 := seed_triple_base_read 0
  have h1 := seed_triple_base_read 1
  have h2 := seed_triple_base_read 2
  dsimp only at h0 h1 h2
  rw [if_pos rfl,d_0] at h0
  rw [if_neg (by decide : (1:Fin 3)≠0),d_0,d_1] at h1
  rw [if_neg (by decide : (2:Fin 3)≠0),d_0,d_2] at h2
  unfold seedTripleOrientationSlope
  dsimp only
  have a0 := congrArg Prod.fst h0
  have a1 := congrArg Prod.fst h1
  have a2 := congrArg Prod.fst h2
  have u0 := congrArg Prod.snd h0
  have u1 := congrArg Prod.snd h1
  have u2 := congrArg Prod.snd h2
  dsimp only at a0 a1 a2 u0 u1 u2
  rw [a0,a1,a2,u0,u1,u2]
  simp only [Pi.add_apply, Pi.single_apply]
  simp only [if_true,if_neg (show (1:Fin 3)≠0 by decide),
    if_neg (show (2:Fin 3)≠0 by decide),if_neg (show (1:Fin 3)≠2 by decide),
    if_neg (show (2:Fin 3)≠1 by decide),zero_add,add_zero,sub_zero]
  norm_num

#print axioms seed_triple_orientation_exact_factor
#print axioms seed_triple_orientation_exact_initial_slope
end
end LeanSuite.PPTSlot
