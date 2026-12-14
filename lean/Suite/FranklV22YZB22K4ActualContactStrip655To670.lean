import Suite.FranklV22YZB22K4ContactProgram
namespace FranklV22YZB22K4ActualContactStrip655To670
open Real Set
open FranklV22YZB22Support (GH4 ell coeff4)
open FranklV22YZB22K4Contact (edgeAnchorDD original_K4_contact_from_paid_curvature)
open FranklV22YZB22K4ContactProgram (tile tile_sound)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZB18SlopePrice (edgeD)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZIntervals (QInterval Holds)

def Ubox : QInterval := ⟨0.611,0.710⟩
def Qbox : QInterval := ⟨0.655,0.670⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem local_contact_certificate : tile 10 Ubox Qbox=true := by native_decide

theorem certified_contact_values {q p : ℝ}
    (Q : q∈Icc (0.655:ℝ) 0.670)
    (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    ell q<edgeD (√p) ∧ 0<edgeAnchorDD q p+2*coeff4 q := by
  have Q0 : 0<q := (by norm_num : (0:ℝ)<0.655).trans_le Q.1
  have L : (0.655:ℝ)^2≤q^2 := (sq_le_sq₀ (by norm_num) Q0.le).mpr Q.1
  have R : q^2≤(0.670:ℝ)^2 := (sq_le_sq₀ Q0.le (by norm_num)).mpr Q.2
  have PL : (0.611:ℝ)^2≤p := by linarith only [L,P.1]
  have PU : p≤(0.710:ℝ)^2 := by linarith only [R,P.2]
  have P0 : 0≤p := (sq_nonneg (0.611:ℝ)).trans PL
  have UL := sqrt_le_sqrt PL
  have UH := sqrt_le_sqrt PU
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.611)] at UL
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.710)] at UH
  have HU : Holds Ubox (√p) := by
    constructor
    · exact_mod_cast UL
    · exact_mod_cast UH
  have HQ : Holds Qbox q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  have U : √p∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.611).trans_le UL,
    UH.trans_lt (by norm_num)⟩
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨(by norm_num : (0.629:ℝ)≤0.655).trans Q.1,
    Q.2.trans (by norm_num)⟩
  simpa only [sq_sqrt P0] using tile_sound 10 _ _ local_contact_certificate HU HQ U QR

/-- An entire genuine B.22/K4 contact band for a nonzero-width fitted-q strip. -/
theorem original_K4_contact_strip {q p : ℝ}
    (Q : q∈Icc (0.655:ℝ) 0.670)
    (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    GH4 q p≤G sourceS q p := by
  have Q0 : 0<q := (by norm_num : (0:ℝ)<0.655).trans_le Q.1
  have L : (0.655:ℝ)^2≤q^2 := (sq_le_sq₀ (by norm_num) Q0.le).mpr Q.1
  have R : q^2≤(0.670:ℝ)^2 := (sq_le_sq₀ Q0.le (by norm_num)).mpr Q.2
  refine original_K4_contact_from_paid_curvature ?_ ?_ P ?_ ?_
  · intro x X
    exact ⟨by linarith only [L,X.1],by linarith only [R,X.2]⟩
  · exact ⟨by linarith,by linarith⟩
  · exact fun x X=>(certified_contact_values Q X).1.le
  · exact fun x X=>(certified_contact_values Q X).2.le

end FranklV22YZB22K4ActualContactStrip655To670
#print axioms FranklV22YZB22K4ActualContactStrip655To670.local_contact_certificate
#print axioms FranklV22YZB22K4ActualContactStrip655To670.original_K4_contact_strip
