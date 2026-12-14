import Suite.FranklV22ShiftCappedVertices
import Suite.FranklV22ShiftTwoPointMin
import Suite.FranklV22ShiftMeshCell
import Suite.FranklV22ShiftMeshTables
import Suite.FranklV22ShiftMeshReplay

namespace FranklV22ShiftMeshOptimize
open Finset Set FranklV22ShiftVertexSupport FranklV22ShiftCappedVertices
open FranklV22ShiftMeshTables FranklV22ShiftMeshCell FranklV22ShiftTwoPointMin FranklV22ShiftExtremeMin
open FranklV22ShiftExtremeSupport FranklV22ShiftKernel FranklV22ShiftEntropyConcave
abbrev J := Fin 69
noncomputable def m : ℝ := FranklV22ShiftMeshReplay.s
noncomputable def E (i : J) : ℝ := H i
noncomputable def V' (i : J) : ℝ := V i
noncomputable def η : ℝ := FranklV22ShiftMeshReplay.floorE
noncomputable def sr : ℝ := FranklV22ShiftMeshReplay.theta
noncomputable def γ : ℝ := FranklV22ShiftMeshReplay.gamma
noncomputable def ε : ℝ := FranklV22ShiftMeshReplay.eps

noncomputable def P := {p : J→ℝ | p∈meanSimplex (fun i : J=>z i) m ∧ η≤∑ i,p i*E i}

noncomputable def rawScore (p : J→ℝ) :=
  -sr*(1+0.1)*0.0074+γ*(R:ℝ)+(1-sr)*
  ((1+0.1)*(∑ i,∑ j,p i*p j*h (z i*z j))+γ*(∑ i,p i*V' i)-
    (1+0.1+γ)*(ε+(∑ i,p i*E i)))

theorem sr_unit : 0≤sr ∧ sr≤1 := by norm_num [sr,FranklV22ShiftMeshReplay.theta,FranklV22ShiftMeshReplay.s]

theorem compactP : IsCompact P := by
  apply (compact_meanSimplex (fun i : J => z i) m).inter_right
  change IsClosed {p : J→ℝ | η≤∑ i,p i*E i}
  exact isClosed_le continuous_const (by fun_prop)

theorem convexP : Convex ℝ P := by
  intro p hp q hq a b ha hb hab
  refine ⟨(convex_meanSimplex (fun i : J => z i) m) hp.1 hq.1 ha hb hab,?_⟩
  change _≤∑ i,(a*p i+b*q i)*E i
  simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  have hh := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
  rw [←add_mul,hab,one_mul] at hh
  exact hh

theorem raw_concave : ConcaveOn ℝ P rawScore := by
  refine ⟨convexP,?_⟩
  intro p hp q hq a b ha hb hab
  have hx (i : J) : 0≤z i ∧ z i≤1 := cell_bound i (by omega)
  have hh := FranklV22ShiftEntropyClosed.entropy_kernel_concave (fun i : J => z i)
    (fun _ => 0) p q 0 m hx hp.1.2.2 hq.1.2.2 ha hb hab
  dsimp only [functional,FranklV22ShiftMomentConcavity.blend] at hh
  simp only [zero_mul,mul_zero,sub_zero,sum_const_zero] at hh
  change a*rawScore p+b*rawScore q ≤ rawScore (fun i => a*p i+b*q i)
  unfold rawScore
  have hV : (∑ i,(a*p i+b*q i)*V' i) = a*(∑ i,p i*V' i)+b*(∑ i,q i*V' i) := by
    simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  have hE : (∑ i,(a*p i+b*q i)*E i) = a*(∑ i,p i*E i)+b*(∑ i,q i*E i) := by
    simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [hV,hE]
  dsimp only
  have hr := mul_nonneg (sub_nonneg.mpr sr_unit.2) (by norm_num : (0:ℝ)≤1+0.1)
  have hⱼ := mul_le_mul_of_nonneg_left hh hr
  nlinarith only [hⱼ, congrArg (fun x => x*(-sr*(1+0.1)*0.0074+γ*(R:ℝ)-(1-sr)*(1+0.1+γ)*ε)) hab]

/-- The exact analytic mesh objective attains its minimum on a vector
supported on at most three nodes; a three-node minimizer is tight. -/
theorem mesh_minimizer {p : J→ℝ} (hp : p∈P) :
    ∃ q∈P, rawScore q≤rawScore p ∧
      (univ.filter (fun i => 0<q i)).card≤3 ∧
      ((univ.filter (fun i => 0<q i)).card=3 → (∑ i,q i*E i)=η) := by
  have hc : Continuous rawScore := by unfold rawScore; fun_prop
  obtain ⟨q,hq,hmin⟩ := exists_extreme_min compactP ⟨p,hp⟩ hc raw_concave
  let a : Bool→J→ℝ := fun c i => if c then z i else 1
  let b : Bool→ℝ := fun c => if c then m else 1
  have hP : P=capped a b E η := by
    ext z
    change (z∈meanSimplex (fun i : J => FranklV22ShiftMeshCell.z i) m ∧ _) ↔ (z∈slice a b ∧ _)
    have h₁ : z∈meanSimplex (fun i : J => FranklV22ShiftMeshCell.z i) m ↔ z∈slice a b := by
      constructor
      · intro hz
        refine ⟨hz.1,?_⟩
        intro c
        cases c
        · simpa only [a,b,Bool.false_eq_true,if_false,mul_one] using hz.2.1
        · simpa only [a,b,if_true] using hz.2.2
      · intro hz
        refine ⟨hz.1,?_,?_⟩
        · simpa only [a,b,Bool.false_eq_true,if_false,mul_one] using hz.2 false
        · simpa only [a,b,if_true] using hz.2 true
    exact and_congr_left' h₁
  have hcap := capped_vertex_support (hP ▸ hq)
  simp only [Fintype.card_bool] at hcap
  have hq' := extremePoints_subset hq
  refine ⟨q,hq',hmin p hp,hcap.1,?_⟩
  intro h3
  apply le_antisymm _ hq'.2
  by_contra hh
  have hh' := hcap.2 (lt_of_not_ge hh)
  omega

end FranklV22ShiftMeshOptimize
#print axioms FranklV22ShiftMeshOptimize.mesh_minimizer
