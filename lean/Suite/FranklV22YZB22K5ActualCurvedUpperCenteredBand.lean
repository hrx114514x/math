import Suite.FranklV22YZB22K5UpperCenterAdaptive
namespace FranklV22YZB22K5ActualCurvedUpperCenteredBand
open Set Real
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5UpperCenterAdaptive (cover cover_exact)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

def Ubox : QInterval := ⟨0.754,0.970⟩
def Qbox : QInterval := ⟨0.724,0.726⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem exact_curved_band : cover 11 Ubox Qbox=true := by native_decide

theorem actual_K5_curved_upper_band {p q : ℝ}
    (P : p∈Icc (0.57:ℝ) 0.94) (Q : q∈Icc (0.724:ℝ) 0.726)
    (O : q^2+0.055<p) : GH5 q p<G sourceS q p := by
  have P0 : 0<p := (by norm_num : (0:ℝ)<0.57).trans_le P.1
  have A : (0.754:ℝ)^2≤p := (by norm_num : (0.754:ℝ)^2≤0.57).trans P.1
  have B : p≤(0.970:ℝ)^2 := P.2.trans (by norm_num)
  have L := sqrt_le_sqrt A
  have R := sqrt_le_sqrt B
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.754)] at L
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.970)] at R
  have HU : Holds Ubox (√p) := ⟨by exact_mod_cast L,by exact_mod_cast R⟩
  have HQ : Holds Qbox q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have U : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr P0,R.trans_lt (by norm_num)⟩
  have QR : q∈Icc (0.700:ℝ) 0.800 :=
    ⟨(by norm_num : (0.700:ℝ)≤0.724).trans Q.1,Q.2.trans (by norm_num)⟩
  have P' : q^2+0.055<(√p)^2 := by rwa [sq_sqrt P0.le]
  simpa only [sq_sqrt P0.le] using cover_exact 11 HU HQ U QR P' exact_curved_band

end FranklV22YZB22K5ActualCurvedUpperCenteredBand
#print axioms FranklV22YZB22K5ActualCurvedUpperCenteredBand.actual_K5_curved_upper_band
