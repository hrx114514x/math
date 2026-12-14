import Suite.FranklV22ShiftJoin
import Suite.FranklV22ShiftKernelGlue
import Suite.FranklV22ShiftCommonCell

namespace FranklV22ShiftActualMinorant
open Real Set Finset FranklV22ShiftKernelJensen FranklV22ShiftKernelTail FranklV22ShiftKernelGlue
open FranklV22ShiftJoinNumbers FranklV22ShiftJoin FranklV22ShiftCommonCell FranklV22ShiftExtremeSupport
open FranklV22ShiftKernel

theorem kzero (k : ℝ) : kfun k 0=0 := by simp [kfun,FranklV22ShiftEntropyConcave.h]

theorem K_concave (k : ℝ) : ConcaveOn ℝ (Icc 0 1) (kfun k) := by
  have hf : FranklV22ShiftEntropyConcave.h = binEntropy := by
    ext u
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold FranklV22ShiftEntropyConcave.h negMulLog
    ring
  refine ⟨convex_Icc 0 1,?_⟩
  intro z hz w hw b c hb hc hbc
  have hh := strictConcave_binEntropy.concaveOn.2 hz hw hb hc hbc
  unfold kfun
  rw [hf]
  change b*binEntropy z+c*binEntropy w≤binEntropy (b*z+c*w) at hh
  change b*(binEntropy z-k*z)+c*(binEntropy w-k*w)≤binEntropy (b*z+c*w)-k*(b*z+c*w)
  linarith only [hh]

theorem K_nonneg_before {k a z : ℝ} (ha : 0<a) (ha1 : a≤1) (hz : 0≤z) (hza : z≤a)
    (hK : 0≤kfun k a) : 0≤kfun k z := by
  have hb : 0≤z/a := div_nonneg hz ha.le
  have hc : 0≤1-z/a := sub_nonneg.mpr ((div_le_one ha).mpr hza)
  have hbc : z/a+(1-z/a)=1 := by ring
  have hh := (K_concave k).2 (show a∈Icc (0:ℝ) 1 from ⟨ha.le,ha1⟩)
    (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) hb hc hbc
  change z/a*kfun k a+(1-z/a)*kfun k 0 ≤ kfun k (z/a*a+(1-z/a)*0) at hh
  simp only [kzero,mul_zero,add_zero,div_mul_cancel₀ _ ha.ne'] at hh
  exact (mul_nonneg hb hK).trans hh

theorem K_antitone_after {k z : ℝ} (hz : 0<z) (hz1 : z<1) (hSlope : K' k z≤0) :
    AntitoneOn (kfun k) (Icc z 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc z 1) (K_continuous k).continuousOn
  · intro w hw
    rw [interior_Icc] at hw
    exact (K_derive (k := k) (hz.trans hw.1) hw.2).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Icc] at hw
    rw [(K_derive (k := k) (hz.trans hw.1) hw.2).deriv]
    exact (K'_antitone k ⟨hz,hz1⟩ ⟨hz.trans hw.1,hw.2⟩ hw.1.le).trans hSlope

theorem lower_geometric {k x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hx1 : x≤1) (hy1 : y≤1)
    (hxK : 0≤kfun k (x*x)) (hyK : 0≤kfun k (y*y)) :
    sqrt (kfun k (x*x))*sqrt (kfun k (y*y))≤kfun k (x*y) := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [kzero]
  rcases eq_or_lt_of_le hy with rfl | hy
  · simp [kzero]
  exact entropy_geometric k x y hx hy hx1 hy1 hxK hyK

theorem tail_nonneg_x {k x a y : ℝ}
    (hx : 0≤x) (ha : 0<a) (hxa : x≤a) (ha1 : a<1) (hay : a≤y) (hy1 : y≤1)
    (hSlope : K' k (a*a)≤0) :
    defect k x y≤defect k x a := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp only [defect,zero_mul,kzero,mul_zero,zero_add,sub_zero]
    have hA : a*a<1 := by nlinarith [mul_pos ha (sub_pos.mpr ha1)]
    have hs := K_antitone_after (mul_pos ha ha) hA hSlope
    have hyy : a*a≤y*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hay) ((add_pos ha (ha.trans_le hay)).le)]
    have hY : y*y≤1 := by nlinarith [mul_nonneg (ha.le.trans hay) (sub_nonneg.mpr hy1)]
    exact hs ⟨le_rfl,hA.le⟩ ⟨hyy,hY⟩ hyy
  · exact actual_tail hx hxa ha1 hSlope ⟨le_rfl,ha1.le⟩ ⟨hay,hy1⟩ hay

end FranklV22ShiftActualMinorant
#print axioms FranklV22ShiftActualMinorant.tail_nonneg_x
