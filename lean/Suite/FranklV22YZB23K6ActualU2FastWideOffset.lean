import Suite.FranklV22YZB23K6ActualU2FastNarrow
namespace FranklV22YZB23K6ActualU2FastWideOffset
open Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB23K6ActualU2 (Qb cover cover_sound actual_narrow_U2_gt_five)
open FranklV22YZB23K6CommonCurvature (U2 U actual_U_second)
def leftBox : QInterval := ⟨-0.012,-0.0001⟩
def rightBox : QInterval := ⟨0.0001,0.012⟩
theorem left_cert : cover 7 leftBox Qb=true := by native_decide
theorem right_cert : cover 7 rightBox Qb=true := by native_decide

theorem actual_full_offset_U2_gt_five {q x : ℝ} (Q : q∈Icc (0.6499:ℝ) 0.6501)
    (X : |x-q|≤0.012) : (5:ℝ)<U2 q x := by
  have HQ : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  obtain ⟨XL,XR⟩ := abs_le.mp X
  by_cases L : x-q≤ -(0.0001:ℝ)
  · have HX : Holds leftBox (x-q) :=
      ⟨by simpa [leftBox,Rat.cast_ofScientific] using XL,
        by simpa [leftBox,Rat.cast_ofScientific] using L⟩
    simpa only [show q+(x-q)=x by ring] using cover_sound 7 HX HQ QR X left_cert
  by_cases R : (0.0001:ℝ)≤x-q
  · have HX : Holds rightBox (x-q) := ⟨by exact_mod_cast R,by exact_mod_cast XR⟩
    simpa only [show q+(x-q)=x by ring] using cover_sound 7 HX HQ QR X right_cert
  exact actual_narrow_U2_gt_five Q (abs_le.mpr ⟨(lt_of_not_ge L).le,(lt_of_not_ge R).le⟩)

theorem actual_full_offset_U_curvature_gt_five {q x : ℝ}
    (Q : q∈Icc (0.6499:ℝ) 0.6501) (X : |x-q|<0.012) : (5:ℝ)<deriv (deriv (U q)) x := by
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  rw [(actual_U_second QR X).deriv]
  exact actual_full_offset_U2_gt_five Q X.le
end FranklV22YZB23K6ActualU2FastWideOffset
#print axioms FranklV22YZB23K6ActualU2FastWideOffset.actual_full_offset_U_curvature_gt_five

