import Suite.FranklV22YZB22K4OffContact
namespace FranklV22YZB22K4UpperInterior
open Real Set
open FranklV22YZB22Support (GH4)
open FranklV22YZB22K4OffContact (tile tile_sound)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZIntervals (QInterval Holds)

def Ubox : QInterval := ⟨0.721,0.949⟩
def Qbox : QInterval := ⟨0.6499,0.6501⟩
theorem real_upper_interior_certificate : tile 9 Ubox Qbox=true := by native_decide

theorem actual_K4_upper_interior {p q : ℝ}
    (P : p∈Icc (0.52:ℝ) 0.90) (Q : q∈Icc (0.6499:ℝ) 0.6501) :
    GH4 q p<G sourceS q p := by
  have P0 : 0<p := (by norm_num : (0:ℝ)<0.52).trans_le P.1
  have Q0 : 0<q := (by norm_num : (0:ℝ)<0.6499).trans_le Q.1
  have PU : p≤(0.949:ℝ)^2 := P.2.trans (by norm_num)
  have PL : (0.721:ℝ)^2≤p := (by norm_num : (0.721:ℝ)^2≤0.52).trans P.1
  have L := sqrt_le_sqrt PL
  have H := sqrt_le_sqrt PU
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.721)] at L
  rw [sqrt_sq (by norm_num : (0:ℝ)≤0.949)] at H
  have HU : Holds Ubox (√p) := by
    constructor
    · exact_mod_cast L
    · exact_mod_cast H
  have HQ : Holds Qbox q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  have UR : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr P0,H.trans_lt (by norm_num)⟩
  have QR : q∈Icc (0.629:ℝ) 0.700 := ⟨(by norm_num : (0.629:ℝ)≤0.6499).trans Q.1,
    Q.2.trans (by norm_num)⟩
  have O : q^2≤(√p)^2 := by
    rw [sq_sqrt P0.le]
    exact ((sq_le_sq₀ Q0.le (by norm_num : (0:ℝ)≤0.6501)).mpr Q.2).trans
      ((by norm_num : (0.6501:ℝ)^2 ≤0.52).trans P.1)
  simpa only [sq_sqrt P0.le] using tile_sound 9 _ _ real_upper_interior_certificate HU HQ UR QR O

end FranklV22YZB22K4UpperInterior
#print axioms FranklV22YZB22K4UpperInterior.real_upper_interior_certificate
#print axioms FranklV22YZB22K4UpperInterior.actual_K4_upper_interior
