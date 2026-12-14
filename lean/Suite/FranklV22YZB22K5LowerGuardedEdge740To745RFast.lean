import Suite.FranklV22YZB22K5GuardedEdgeFast
namespace FranklV22YZB22K5LowerGuardedEdge740To745RFast
open Set Real
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5GuardedEdgeFast (cover cover_exact)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

def Ubox : QInterval := ⟨0.648,0.720⟩
def Qbox : QInterval := ⟨0.740,0.745⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem exact_curved_band : cover 12 Ubox Qbox=true := by native_decide

theorem actual_K5_lower_guarded_edge {p q : ℝ}
    (PL : (0.420:ℝ)≤p) (PR : p<q^2-0.055) (Q : q∈Icc (0.740:ℝ) 0.745) : GH5 q p<G sourceS q p := by
  have P0 : 0<p := (by norm_num : (0:ℝ)<0.420).trans_le PL
  have A : (0.648:ℝ)^2≤p := (by norm_num : (0.648:ℝ)^2≤0.420).trans PL
  have Bq : q^2≤(0.745:ℝ)^2 := (sq_le_sq₀ (by linarith [Q.1] : 0≤q) (by norm_num)).mpr Q.2
  have B : p≤(0.720:ℝ)^2 := by norm_num at Bq ⊢; linarith only [Bq,PR]
  have L := sqrt_le_sqrt A
  have R := sqrt_le_sqrt B
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.648)] at L
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.720)] at R
  have HU : Holds Ubox (√p) := ⟨by exact_mod_cast L,by exact_mod_cast R⟩
  have HQ : Holds Qbox q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have U : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr P0,R.trans_lt (by norm_num)⟩
  have QR : q∈Icc (0.700:ℝ) 0.800 := ⟨(by norm_num : (0.700:ℝ)≤0.740).trans Q.1,
    Q.2.trans (by norm_num)⟩
  have D : (√p)^2<q^2-0.055 := by rwa [sq_sqrt P0.le]
  simpa only [sq_sqrt P0.le] using cover_exact 12 HU HQ U QR D exact_curved_band

end FranklV22YZB22K5LowerGuardedEdge740To745RFast
#print axioms FranklV22YZB22K5LowerGuardedEdge740To745RFast.actual_K5_lower_guarded_edge
