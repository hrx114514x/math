import Suite.FranklV22YZB23K6Head
namespace FranklV22YZB23K6HeadRepresentative
open Set FranklV22YZIntervals
open FranklV22YZB23K6Head (cover cover_sound)
open FranklV22YZB23K6Moment (headV2)
def Xb : QInterval := ⟨0.6379,0.6621⟩
def Qb : QInterval := ⟨0.6499,0.6501⟩
theorem cert : cover 7 Xb Qb=true := by native_decide
theorem actual_head_representative {q x : ℝ} (Q : q∈Icc (0.6499:ℝ) 0.6501)
    (X : |x-q|≤0.012) : headV2 q x<110 := by
  obtain ⟨A,B⟩ := abs_le.mp X
  have H : x∈Icc (0.6379:ℝ) 0.6621 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have HX : Holds Xb x := ⟨by exact_mod_cast H.1,by exact_mod_cast H.2⟩
  have HQ : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  exact cover_sound 7 HX HQ ⟨by linarith [Q.1],by linarith [Q.2]⟩ cert
end FranklV22YZB23K6HeadRepresentative
#print axioms FranklV22YZB23K6HeadRepresentative.actual_head_representative

