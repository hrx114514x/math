import Suite.FranklV22YZB23K6ActualU2FastWideOffset
namespace FranklV22YZB23K6ActualU2FastMidFit
open Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB23K6ActualU2 (cover cover_sound)
open FranklV22YZB23K6ActualU2FastWideOffset (actual_full_offset_U2_gt_five)
open FranklV22YZB23K6CommonCurvature (U2 U actual_U_second)
def Xb : QInterval := ⟨-0.012,0.012⟩
def leftQ : QInterval := ⟨0.645,0.6499⟩
def rightQ : QInterval := ⟨0.6501,0.655⟩
theorem left_cert : cover 9 Xb leftQ=true := by native_decide
theorem right_cert : cover 9 Xb rightQ=true := by native_decide
theorem actual_mid_fit_U2_gt_five {q x : ℝ} (Q : q∈Icc (0.645:ℝ) 0.655)
    (X : |x-q|≤0.012) : (5:ℝ)<U2 q x := by
  obtain ⟨L,U⟩ := abs_le.mp X
  have HX : Holds Xb (x-q) := ⟨by simpa [Xb,Rat.cast_ofScientific] using L,by exact_mod_cast U⟩
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  by_cases A : q≤(0.6499:ℝ)
  · have HQ : Holds leftQ q := ⟨by exact_mod_cast Q.1,by exact_mod_cast A⟩
    simpa only [show q+(x-q)=x by ring] using cover_sound 9 HX HQ QR X left_cert
  by_cases B : (0.6501:ℝ)≤q
  · have HQ : Holds rightQ q := ⟨by exact_mod_cast B,by exact_mod_cast Q.2⟩
    simpa only [show q+(x-q)=x by ring] using cover_sound 9 HX HQ QR X right_cert
  exact actual_full_offset_U2_gt_five ⟨(lt_of_not_ge A).le,(lt_of_not_ge B).le⟩ X

theorem actual_mid_fit_U_curvature_gt_five {q x : ℝ}
    (Q : q∈Icc (0.645:ℝ) 0.655) (X : |x-q|<0.012) : (5:ℝ)<deriv (deriv (U q)) x := by
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  rw [(actual_U_second QR X).deriv]
  exact actual_mid_fit_U2_gt_five Q X.le
end FranklV22YZB23K6ActualU2FastMidFit
#print axioms FranklV22YZB23K6ActualU2FastMidFit.actual_mid_fit_U_curvature_gt_five

