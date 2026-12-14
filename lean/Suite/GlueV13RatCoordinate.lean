import Suite.GlueV11Actual
import Suite.GlueV13Rational

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "I" => Coord A₁ A₂ B₁ B₂
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "Mrat" => Matrix I I ℚ
local notation "P₀" => commonProjector
noncomputable def castM (X : Mrat) : M₀ := X.map (Rat.castHom ℂ)

def ratAft (X : Mrat) : Mrat := fun x y => X (y.1,x.2) (x.1,y.2)

noncomputable def ratProjector : Mrat := by
  classical
  exact fun x y => if x=p ∧ y=p then 1 else 0

theorem cast_rat_projector : castM (ratProjector : Mrat) = (P₀ : M₀) := by
  classical
  ext i j
  change (Rat.castHom ℂ) (if i=p ∧ j=p then 1 else 0) = pVec i * pVec j
  by_cases hi : i=p
  · subst i
    by_cases hj : j=p
    · subst j
      rw [if_pos ⟨rfl,rfl⟩,map_one,pVec_origin,mul_one]
    · rw [if_neg (fun h => hj h.2),map_zero,pVec_else _ hj,mul_zero]
  · rw [if_neg (fun h => hi h.1),map_zero,pVec_else _ hi,zero_mul]

theorem rational_normalized_coordinate_seed (X : Mrat) (i : Bool)
    (hX : (castM X).PosSemidef) (hT : (aft (castM X)).PosSemidef)
    (rc : matRect i (castM X)) (hp : pVec ∈ ran (castM X))
    (hE : coneExtreme (castM X)) (hr : 1 < (castM X).rank) :
    ∃ q : ℚ, 0 < q ∧ NormalizedSeed i ((q:ℂ) • castM X) := by
  obtain ⟨q,qpos,pD,pNo,_⟩ := rational_maximal_common_projector_scale X hX hp
  have qreal : 0 < (q:ℝ) := by exact_mod_cast qpos
  have qne : (q:ℂ) ≠ 0 := by exact_mod_cast qpos.ne'
  have hR := rigid_of_coneExtreme hX hT hE
  have t1 := real_smul_psd (q:ℝ) qreal.le hT
  have t2 := rigid_smul_positive hR (q:ℝ) qreal
  refine ⟨q,qpos,⟨matRect_smul rc _,?_,pD,pNo,?_,?_⟩⟩
  · rw [aft_smul]
    exact t1
  · rw [aft_smul,ran_smul_of_ne_zero qne,ran_smul_of_ne_zero qne]
    exact noMatched_of_rigid hR hr
  · exact t2

theorem cast_rational_glue (X Y : Mrat) (q r : ℚ) :
    castM (q • X + r • ratAft Y-ratProjector) =
      glue ((q:ℂ) • castM X) ((r:ℂ) • castM Y) := by
  rw [glue,aft_smul,← cast_rat_projector]
  ext i j
  simp only [castM,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,aft,ratAft,map_add,map_mul,map_sub,Rat.coe_castHom]
  push_cast
  rfl

/-- Rational in, rational out, with actual rational maximal scalings.
The two rational seeds are already placed on their common-coordinate
rectangles. This need not choose an irrational spectral congruence. -/
theorem rational_coordinate_glue (X Y : Mrat)
    (hX : (castM X).PosSemidef) (hXT : (aft (castM X)).PosSemidef)
    (hY : (castM Y).PosSemidef) (hYT : (aft (castM Y)).PosSemidef)
    (cX : matRect false (castM X)) (cY : matRect true (castM Y))
    (pX : pVec ∈ ran (castM X)) (pY : pVec ∈ ran (castM Y))
    (eX : coneExtreme (castM X)) (eY : coneExtreme (castM Y))
    (rX : 1 < (castM X).rank) (rY : 1 < (castM Y).rank)
    (lX : (seedMarginalL false (castM X)).PosDef) (mX : (seedMarginalR false (castM X)).PosDef)
    (lY : (seedMarginalL true (castM Y)).PosDef) (mY : (seedMarginalR true (castM Y)).PosDef) :
    ∃ q r : ℚ, 0 < q ∧ 0 < r ∧
      let R : M₀ := castM (q • X + r • ratAft Y-ratProjector)
      R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧ coneExtreme R ∧
      R.rank = (castM X).rank+(aft (castM Y)).rank-1 ∧
      (aft R).rank = (aft (castM X)).rank+(castM Y).rank-1 ∧
      (marginalL R).rank = Fintype.card A₁ + Fintype.card A₂ + 1 ∧
      (marginalR R).rank = Fintype.card B₁ + Fintype.card B₂ + 1 := by
  obtain ⟨q,qp,N₁⟩ := rational_normalized_coordinate_seed X false hX hXT cX pX eX rX
  obtain ⟨r,rp,N₂⟩ := rational_normalized_coordinate_seed Y true hY hYT cY pY eY rY
  have nq : (q:ℂ) ≠ 0 := by exact_mod_cast qp.ne'
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  obtain ⟨l₁,l₂⟩ := full_local_ranks_glued N₁ N₂
    (fullLocal_smul nq (fullLocal_of_principal cX lX mX))
    (fullLocal_smul nr (fullLocal_of_principal cY lY mY))
  obtain ⟨p,t,n,a,b,e⟩ := normalized_gluing N₁ N₂
  rw [aft_smul,rank_smul_ne_zero nq,rank_smul_ne_zero nr] at a
  rw [aft_smul,rank_smul_ne_zero nq,rank_smul_ne_zero nr] at b
  refine ⟨q,r,qp,rp,?_⟩
  change (castM (q • X + r • ratAft Y-ratProjector)).PosSemidef ∧ _
  rw [cast_rational_glue]
  exact ⟨p,t,n,e,a,b,l₁,l₂⟩

#print axioms rational_coordinate_glue
end LeanSuite.GlueV10
