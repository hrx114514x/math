import Suite.FranklV22YZB23K6ActualU2FastNarrow

namespace FranklV22YZB23K6ActualU2FastFit640To645
open Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB23K6ActualU2 (cover cover_sound)
open FranklV22YZB23K6CommonCurvature (U2 U actual_U_second)

def Xb : QInterval := ⟨-0.012,0.012⟩
def Qb : QInterval := ⟨0.640,0.645⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem exact_cert : cover 10 Xb Qb=true := by native_decide

theorem actual_K6_offset_U2_gt_five {q x : ℝ} (Q : q∈Icc (0.640:ℝ) 0.645)
    (X : |x-q|≤0.012) : (5:ℝ)<U2 q x := by
  obtain ⟨L,R⟩ := abs_le.mp X
  have HX : Holds Xb (x-q) := ⟨by simpa [Xb,Rat.cast_ofScientific] using L,by exact_mod_cast R⟩
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have HQ : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  simpa only [show q+(x-q)=x by ring] using cover_sound 10 HX HQ QR X exact_cert

theorem actual_K6_offset_curvature_gt_five {q x : ℝ}
    (Q : q∈Icc (0.640:ℝ) 0.645) (X : |x-q|<0.012) : (5:ℝ)<deriv (deriv (U q)) x := by
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  rw [(actual_U_second QR X).deriv]
  exact actual_K6_offset_U2_gt_five Q X.le

end FranklV22YZB23K6ActualU2FastFit640To645
#print axioms FranklV22YZB23K6ActualU2FastFit640To645.actual_K6_offset_curvature_gt_five
