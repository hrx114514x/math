import Suite.PrattResumeLabelDepthActualMeanIdentity
import Suite.PrattResumeLabelDepthScalarTransfer
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1300000

def prattLabelChildMass (u : ℝ) (q : ℕ) : ℝ := Real.log (q:ℝ)/u

theorem pratt_label_depth_actual_child_subprobability (p : ℕ) (hp : p.Prime)
    (u : ℝ) (hu : 0<u) (hpu : Real.log (p:ℝ)≤u) :
    (∀ q∈children p,0<prattLabelChildMass u q) ∧
      (∑ q∈children p,prattLabelChildMass u q)≤1 := by
  constructor
  · intro q hq
    have hq' := child_prime hq
    exact div_pos (Real.log_pos (by exact_mod_cast hq'.one_lt)) hu
  · unfold prattLabelChildMass
    rw [←Finset.sum_div,div_le_iff₀ hu,one_mul]
    exact (children_log_sum_le hp).trans hpu

/-- Actual finite prime-child recursion for the fluctuation mark. Retains both
the missing child log mass and the exact normalized vertex term. -/
theorem pratt_label_depth_marked_actual_root_recursion (p : ℕ) (hp : 2<p)
    (c u : ℝ) (hc : 0<c) (hu : 0<u) :
    (prattLabelDepthPathLength p:ℝ)/(c*u)-Real.log u=
      ((vertices p:ℝ)-1)/(c*u)+
        (∑ q∈children p,prattLabelChildMass u q*prattLabelNormalizedPathLength c q)+
        (∑ q∈children p,prattLabelChildMass u q*Real.log (prattLabelChildMass u q))+
        ((∑ q∈children p,prattLabelChildMass u q)-1)*Real.log u := by
  have hP' : 0<vertices p := by
    rw [vertices_step hp]
    omega
  have hP : (prattLabelDepthPathLength p:ℝ)=
      (∑ q∈children p,(prattLabelDepthPathLength q:ℝ))+(vertices p:ℝ)-1 := by
    have H := congrArg (fun k : ℕ=>(k:ℝ)) (pratt_label_depth_path_length_recursion hp)
    dsimp only at H
    rw [Nat.cast_sub (by have h := hP'; omega),Nat.cast_add,Nat.cast_sum,Nat.cast_one] at H
    exact H
  have hQ (q : ℕ) (hq : q∈children p) :
      (prattLabelDepthPathLength q:ℝ)/(c*u)=
        prattLabelChildMass u q*prattLabelNormalizedPathLength c q+
        prattLabelChildMass u q*Real.log (prattLabelChildMass u q)+
        prattLabelChildMass u q*Real.log u := by
    have hL : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (child_prime hq).one_lt)
    unfold prattLabelChildMass prattLabelNormalizedPathLength
    rw [Real.log_div hL.ne' hu.ne']
    field_simp [hc.ne',hu.ne',hL.ne'] <;> ring
  have hQS :
    (∑ q∈children p,(prattLabelDepthPathLength q:ℝ)/(c*u))=
      (∑ q∈children p,prattLabelChildMass u q*prattLabelNormalizedPathLength c q)+
        (∑ q∈children p,prattLabelChildMass u q*Real.log (prattLabelChildMass u q))+
        (∑ q∈children p,prattLabelChildMass u q)*Real.log u := by
    calc
      _ = ∑ q∈children p,(prattLabelChildMass u q*prattLabelNormalizedPathLength c q+
        prattLabelChildMass u q*Real.log (prattLabelChildMass u q)+
        prattLabelChildMass u q*Real.log u) := Finset.sum_congr rfl hQ
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [hP,sub_div,add_div,Finset.sum_div,hQS,sub_div]
  ring

#print axioms pratt_label_depth_actual_child_subprobability
#print axioms pratt_label_depth_marked_actual_root_recursion
end
end Pratt
