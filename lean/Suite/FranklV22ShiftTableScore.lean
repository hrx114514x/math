import Suite.FranklV22ShiftMeshOptimize
import Suite.FranklV22ShiftAnalyticTableHU
import Suite.FranklV22ShiftVertexScore
import Suite.FranklV22ShiftTwoAtomLift

namespace FranklV22ShiftTableScore
open Real Finset FranklV22ShiftMeshOptimize FranklV22ShiftMeshCell FranklV22ShiftAnalyticTableHU
open FranklV22ShiftVertexScore FranklV22ShiftMeshReplay FranklV22ShiftMeshTables FranklV10ShiftMesh
open FranklV22ShiftTwoAtomLift

noncomputable def Ut (i j : J) : ℝ := U i j

noncomputable def tableScore (p : J→ℝ) :=
  -sr*(1+0.1)*0.0074+γ*(R:ℝ)+(1-sr)*
  ((1+0.1)*(∑ i,∑ j,p i*p j*Ut i j)+γ*(∑ i,p i*V' i)-
    (1+0.1+γ)*(ε+(∑ i,p i*E i)))

theorem tableScore_le_raw {p : J→ℝ} (hp : p∈P) : tableScore p≤rawScore p := by
  have hu : (∑ i,∑ j,p i*p j*Ut i j)≤∑ i,∑ j,p i*p j*
      FranklV22ShiftEntropyConcave.h (z i*z j) := by
    exact sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (actual_U i.isLt j.isLt) (mul_nonneg (hp.1.1 i) (hp.1.1 j))))
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (add_le_add_right
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤1+0.1)) _) _) (sub_nonneg.mpr sr_unit.2)) _

/-- List-based rational certificate score is literally the finite real table score
when the distribution is supported on the listed pair. -/
theorem score_pair_cast (p : J→ℝ) (i j : J) (hi : i≠j) (a b : ℚ)
    (ha : p i=(a:ℝ)) (hb : p j=(b:ℝ)) (hz : ∀ k∉({i,j}:Finset J),p k=0) :
    tableScore p=(score [(i.val,a),(j.val,b)]:ℝ) := by
  unfold tableScore
  rw [restrict_pairs {i,j} p Ut hz,restrict_weighted {i,j} p V' hz,restrict_weighted {i,j} p E hz]
  simp only [sum_insert (not_mem_singleton.mpr hi),sum_singleton,ha,hb]
  unfold score E V' Ut sr γ ε
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  push_cast
  ring

theorem score_triple_cast (p : J→ℝ) (i k j : J) (h₁ : i≠k) (h₂ : i≠j) (h₃ : k≠j) (a b c : ℚ)
    (ha : p i=(a:ℝ)) (hb : p k=(b:ℝ)) (hc : p j=(c:ℝ))
    (hz : ∀ l∉({i,k,j}:Finset J),p l=0) :
    tableScore p=(score [(i.val,a),(k.val,b),(j.val,c)]:ℝ) := by
  unfold tableScore
  rw [restrict_pairs {i,k,j} p Ut hz,restrict_weighted {i,k,j} p V' hz,restrict_weighted {i,k,j} p E hz]
  have h₁' : i∉({k,j}:Finset J) := by simp [h₁,h₂]
  simp only [sum_insert h₁',sum_insert (not_mem_singleton.mpr h₃),sum_singleton,ha,hb,hc]
  unfold score E V' Ut sr γ ε
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  push_cast
  ring
end FranklV22ShiftTableScore
#print axioms FranklV22ShiftTableScore.score_triple_cast
