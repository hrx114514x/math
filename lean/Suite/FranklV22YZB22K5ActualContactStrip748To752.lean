import Suite.FranklV22YZB22K5ContactProgram
namespace FranklV22YZB22K5ActualContactStrip748To752
open Real Set
open FranklV22YZB22Support (ell)
open FranklV22YZB22K4Contact (edgeAnchorDD)
open FranklV22YZB22K5EntropyContact (GH5 lambda5 D2 original_K5_contact_from_paid_curvature)
open FranklV22YZB22K5ContactProgram (tile tile_sound)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZB18SlopePrice (edgeD)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZIntervals (QInterval Holds)

def Ubox : QInterval := ⟨0.710,0.788⟩
def Qbox : QInterval := ⟨0.748,0.752⟩
set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem local_contact_certificate : tile 8 Ubox Qbox=true := by native_decide

theorem certified_contact_values {q p : ℝ}
    (Q : q∈Icc (0.748:ℝ) 0.752)
    (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    ell q<edgeD (√p) ∧ 0<edgeAnchorDD q p+lambda5 q*D2 p := by
  have Q0 : 0<q := (by norm_num : (0:ℝ)<0.748).trans_le Q.1
  have L : (0.748:ℝ)^2≤q^2 := (sq_le_sq₀ (by norm_num) Q0.le).mpr Q.1
  have R : q^2≤(0.752:ℝ)^2 := (sq_le_sq₀ Q0.le (by norm_num)).mpr Q.2
  have PL : (0.710:ℝ)^2≤p := by linarith only [L,P.1]
  have PU : p≤(0.788:ℝ)^2 := by linarith only [R,P.2]
  have P0 : 0≤p := (sq_nonneg (0.710:ℝ)).trans PL
  have UL := sqrt_le_sqrt PL
  have UH := sqrt_le_sqrt PU
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.710)] at UL
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.788)] at UH
  have HU : Holds Ubox (√p) := by
    constructor
    · exact_mod_cast UL
    · exact_mod_cast UH
  have HQ : Holds Qbox q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  have U : √p∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.710).trans_le UL,
    UH.trans_lt (by norm_num)⟩
  have QR : q∈Icc (0.700:ℝ) 0.800 := ⟨(by norm_num : (0.700:ℝ)≤0.748).trans Q.1,
    Q.2.trans (by norm_num)⟩
  simpa only [sq_sqrt P0] using tile_sound 8 _ _ local_contact_certificate HU HQ U QR

/-- An entire genuine B.22/K5 contact band for a nonzero-width fitted-q strip. -/
theorem original_K5_contact_strip {q p : ℝ}
    (Q : q∈Icc (0.748:ℝ) 0.752)
    (P : p∈Icc (q^2-0.055) (q^2+0.055)) :
    GH5 q p≤G sourceS q p := by
  have Q0 : 0<q := (by norm_num : (0:ℝ)<0.748).trans_le Q.1
  have L : (0.748:ℝ)^2≤q^2 := (sq_le_sq₀ (by norm_num) Q0.le).mpr Q.1
  have R : q^2≤(0.752:ℝ)^2 := (sq_le_sq₀ Q0.le (by norm_num)).mpr Q.2
  refine original_K5_contact_from_paid_curvature ⟨(by norm_num : (0.700:ℝ)≤0.748).trans Q.1,Q.2.trans (by norm_num)⟩ ?_ ?_ P ?_ ?_
  · intro x X
    exact ⟨by linarith only [L,X.1],by linarith only [R,X.2]⟩
  · exact ⟨by linarith,by linarith⟩
  · exact fun x X=>(certified_contact_values Q X).1.le
  · exact fun x X=>(certified_contact_values Q X).2.le

end FranklV22YZB22K5ActualContactStrip748To752
#print axioms FranklV22YZB22K5ActualContactStrip748To752.local_contact_certificate
#print axioms FranklV22YZB22K5ActualContactStrip748To752.original_K5_contact_strip
