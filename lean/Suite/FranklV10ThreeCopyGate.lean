import Suite.FranklV10ShiftMarkers

namespace FranklV10ThreeCopyGate
open Finset Set
noncomputable section

def fairSignRate (x d : ℝ) (sign : Bool) := if sign then x+d else x-d

theorem fair_sign_unit {x d : ℝ} (hd : 0≤d) (hdl : d≤x) (hdr : d≤1-x) (s : Bool) :
    fairSignRate x d s∈Icc (0:ℝ) 1 := by
  cases s <;> simp only [fairSignRate,if_true,Bool.false_eq_true,if_false,Set.mem_Icc] <;>
    constructor <;> linarith

theorem fair_sign_retains_marginal (x d : ℝ) :
    (∑ s : Bool,(1/2:ℝ)*fairSignRate x d s)=x := by
  rw [Fintype.sum_bool]
  simp [fairSignRate]
  ring

/-- Exact common fair-sign gate used in THREE-COPY §2. Integrating
private independent Bernoulli arms over the shared sign gives xy+dv. -/
theorem fair_sign_joint (x y d v : ℝ) :
    (∑ s : Bool,(1/2:ℝ)*fairSignRate x d s*fairSignRate y v s)=x*y+d*v := by
  rw [Fintype.sum_bool]
  simp [fairSignRate]
  ring

theorem fair_sign_third_joint (x y z d v w : ℝ) :
    (∑ s : Bool,(1/2:ℝ)*fairSignRate x d s*fairSignRate y v s*fairSignRate z w s)=
      x*y*z+x*v*w+y*d*w+z*d*v := by
  rw [Fintype.sum_bool]
  simp [fairSignRate]
  ring

end
end FranklV10ThreeCopyGate
#print axioms FranklV10ThreeCopyGate.fair_sign_retains_marginal
#print axioms FranklV10ThreeCopyGate.fair_sign_joint
#print axioms FranklV10ThreeCopyGate.fair_sign_third_joint
