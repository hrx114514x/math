import Suite.FranklV22YZExteriorHeldOrientationDeficit

namespace FranklV22YZExteriorHistoricalSeed
open Finset Real FranklV22YZEndpointGibbs
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

theorem held_orientation_vertex_attains (hk : 1<Fintype.card A) (a : A) :
    let x := fun i : A=>if i=a then (1:ℝ) else 0
    let t := 1/(Fintype.card A:ℝ)
    (∑ i,FranklV22YZEarlyCountCurvature.KL (x i) t) =
      heldOrientationExponent (Fintype.card A)*log (Fintype.card A:ℝ) := by
  dsimp only
  let x := fun i : A=>if i=a then (1:ℝ) else 0
  let t := 1/(Fintype.card A:ℝ)
  have X1 : ∑ i,x i=1 := by simp [x]
  have C := held_orientation_simplex_deficit hk x X1
  dsimp only at C
  have P : (∑ i,heldOrientationPhi (heldOrientationExponent (Fintype.card A)) (x i))=0 := by
    apply sum_eq_zero
    intro i _
    by_cases E : i=a <;> simp [x,E,heldOrientationPhi]
  have U : KL x (fun _=>t)=log (Fintype.card A:ℝ) := by
    unfold KL
    rw [sum_eq_single a]
    · simp [x,t,one_div,log_inv]
    · intro b _ E
      simp [x,E]
    · simp
  change heldOrientationExponent (Fintype.card A)*KL x (fun _=>t)-
    (∑ i,FranklV22YZEarlyCountCurvature.KL (x i) t)=_ at C
  rw [U,P] at C
  change (∑ i,FranklV22YZEarlyCountCurvature.KL (x i) t)=_
  linarith only [C]

theorem held_orientation_exponent_necessary (hk : 1<Fintype.card A) (a : A) (c : ℝ)
    (Bound : ∀ x : A→ℝ, (∀ i,0≤x i) → (∑ i,x i=1) →
      (∑ i,FranklV22YZEarlyCountCurvature.KL (x i) (1/(Fintype.card A:ℝ))) ≤
        c*KL x (fun _=>1/(Fintype.card A:ℝ))) :
    heldOrientationExponent (Fintype.card A)≤c := by
  let x := fun i : A=>if i=a then (1:ℝ) else 0
  have X1 : ∑ i,x i=1 := by simp [x]
  have B := Bound x (fun i=>by unfold x; split <;> norm_num) X1
  have Q := held_orientation_vertex_attains hk a
  dsimp only at Q
  have U : KL x (fun _=>1/(Fintype.card A:ℝ))=log (Fintype.card A:ℝ) := by
    unfold KL
    rw [sum_eq_single a]
    · simp [x,one_div,log_inv]
    · intro b _ E
      simp [x,E]
    · simp
  unfold x at B
  rw [Q] at B
  change _≤c*KL x _ at B
  rw [U] at B
  have L : 0<log (Fintype.card A:ℝ) := log_pos (by exact_mod_cast hk)
  exact le_of_mul_le_mul_right B L

end FranklV22YZExteriorHistoricalSeed
#print axioms FranklV22YZExteriorHistoricalSeed.held_orientation_exponent_necessary
