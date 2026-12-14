import Suite.FranklV22YZB22K5UpperFast

namespace FranklV22YZB22K5UpperDerivative
open Real Set Filter
open FranklV22YZIntervals (QInterval Holds point point_ok sub sub_ok)
open FranklV22YZB22K5EntropyContact (GH5 rem remD rem_deriv)
open FranklV22YZB22K5OffContact (edgeMarginE literal_WE literal_phi0 literal_GH5_square
  actual_edge_above_fit GH5E)
open FranklV22YZB22K4Contact (edgeAnchor)
open FranklV22YZB22K4ContactProgram (WE)
open FranklV22YZB22K4Endpoint (phi0E)
open FranklV22YZB22Support (ell)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB19EdgeDerivative (edgeW)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB21K3Mean (val)
open FranklV22YZFastJet (fastJet fastJet_sound)
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds moving_seed fixed_seed)
open FranklV22YZEarlyActualJet (Jet rdiv rmul rmul_ok)
open FranklV22YZEarlyDirectedFull (left right box_cases)
set_option maxHeartbeats 1600000

theorem literal_rem_margin {u q : ℝ} (U : u∈Ioo (0:ℝ) 1) (Q : q∈Icc (0.700:ℝ) 0.800) :
    val u q edgeMarginE=u^2*rem q (u^2) := by
  have P : u^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  change val u q WE-val u q phi0E-u^2*val u q GH5E=_
  rw [literal_WE U Q,literal_phi0 Q,literal_GH5_square U Q]
  unfold rem edgeAnchor
  field_simp [P.1.ne']
  <;> ring

theorem literal_rem_margin_deriv {u q : ℝ}
    (U : u∈Ioo (0:ℝ) 1) (Q : q∈Icc (0.700:ℝ) 0.800) :
    HasDerivAt (fun y : ℝ => val y q edgeMarginE)
      (2*u*rem q (u^2)+u^2*(2*u)*remD q (u^2)) u := by
  have P : u^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos U.1,pow_lt_one₀ U.1.le U.2 two_ne_zero⟩
  have A : HasDerivAt (fun y : ℝ => y^2) (2*u) u := by
    simpa only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using (hasDerivAt_id u).pow 2
  have B := A.mul ((rem_deriv (q:=q) P).comp (h:=fun y : ℝ=>y^2) u A)
  have E : HasDerivAt (fun y : ℝ => y^2*rem q (y^2))
      (2*u*rem q (u^2)+u^2*(2*u)*remD q (u^2)) u := by
    convert B using 1
    simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Function.comp_apply]
    <;> ring
  apply E.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds U.1 U.2] with y Y
  exact literal_rem_margin Y Q

def score (U Q : QInterval) : Option QInterval :=
  (fastJet (liftSeeds U 1) (liftSeeds Q 0) edgeMarginE).map
    (fun J => sub (rmul U J.der) (rmul (point 2) J.val))

def tile (U Q : QInterval) : Bool :=
  match score U Q with
  | none => false
  | some J => decide (0<J.lo)

def cover : ℕ→QInterval→QInterval→Bool
  | 0,U,Q=>tile U Q
  | n+1,U,Q=>tile U Q ||
    if U.hi-U.lo≤Q.hi-Q.lo then cover n U (left Q) && cover n U (right Q)
    else cover n (left U) Q && cover n (right U) Q

theorem score_sound {U Q : QInterval} {u q : ℝ} {J : QInterval}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (H : score U Q=some J) :
    Holds J (2*u^4*remD q (u^2)) := by
  unfold score at H
  cases E : fastJet (liftSeeds U 1) (liftSeeds Q 0) edgeMarginE with
  | none => simp [E] at H
  | some W =>
    simp only [E] at H
    change some (sub (rmul U W.der) (rmul (point 2) W.val))=some J at H
    have HJ := Option.some.inj H
    subst J
    obtain ⟨A,d,D,dd⟩ := fastJet_sound (moving_seed HU) (fixed_seed HQ u) edgeMarginE E
    have D' : d=2*u*rem q (u^2)+u^2*(2*u)*remD q (u^2) :=
      dd.deriv.symm.trans (literal_rem_margin_deriv UR QR).deriv
    have F := sub_ok (rmul_ok HU D) (rmul_ok (point_ok (2:ℚ)) A)
    change Holds _ (u*d-(2:ℝ)*val u q edgeMarginE) at F
    rwa [D',literal_rem_margin UR QR,show
       u*(2*u*rem q (u^2)+u^2*(2*u)*remD q (u^2))-2*(u^2*rem q (u^2))=
        2*u^4*remD q (u^2) by ring] at F

theorem tile_sound {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (H : tile U Q=true) :
    0<remD q (u^2) := by
  unfold tile at H
  cases E : score U Q with
  | none => simp [E] at H
  | some J =>
    have B : 0<J.lo := by simpa [E] using H
    have A := (Rat.cast_pos.mpr B).trans_le (score_sound HU HQ UR QR E).1
    exact pos_of_mul_pos_right A (by positivity)

theorem cover_sound (n : ℕ) {U Q : QInterval} {u q : ℝ}
    (HU : Holds U u) (HQ : Holds Q q) (UR : u∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (H : cover n U Q=true) : 0<remD q (u^2) := by
  induction n generalizing U Q with
  | zero => exact tile_sound HU HQ UR QR H
  | succ n ih =>
    rw [cover] at H
    rcases Bool.or_eq_true_iff.mp H with A|B
    · exact tile_sound HU HQ UR QR A
    split at B
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HQ with X|X
      · exact ih HU X A
      · exact ih HU X C
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HU with X|X
      · exact ih X HQ A
      · exact ih X HQ C

theorem rem_eq_actual {q p : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800)
    (P : p∈Ioo (0:ℝ) 1) (O : q^2≤p) :
    rem q p = G sourceS q p-GH5 q p := by
  change (edgeW (ell q) p-φ (ell q) 0)/p-GH5 q p=
    (φ (ell q) p-φ (ell q) 0)/p-GH5 q p
  rw [actual_edge_above_fit Q P O]

theorem extend_to_80 {q p : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800)
    (P : p∈Icc (0.70:ℝ) 0.80) (A : GH5 q 0.70≤G sourceS q 0.70)
    (B : ∀ z∈Icc (0.70:ℝ) 0.80, 0≤remD q z) : GH5 q p≤G sourceS q p := by
  have t : (0:ℝ)≤q := by linarith [Q.1]
  have SQ : q^2≤(0.800:ℝ)^2 := (sq_le_sq₀ t (by norm_num)).mpr Q.2
  have X (z : ℝ) (Z : z∈Icc (0.70:ℝ) 0.80) : z∈Ioo (0:ℝ) 1 :=
    ⟨Z.1.trans_lt' (by norm_num),Z.2.trans_lt (by norm_num)⟩
  have mono : MonotoneOn (rem q) (Icc (0.70:ℝ) 0.80) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z Z => (rem_deriv (q:=q) (X z Z)).continuousAt.continuousWithinAt
    · exact fun z Z => (rem_deriv (q:=q) (X z (interior_subset Z))).differentiableAt.differentiableWithinAt
    · intro z Z
      rw [(rem_deriv (q:=q) (X z (interior_subset Z))).deriv]
      exact B _ (interior_subset Z)
  have H := mono (show (0.70:ℝ)∈Icc 0.70 0.80 by norm_num) P P.1
  rw [rem_eq_actual Q (X _ (by norm_num)) (by linarith only [SQ]),
      rem_eq_actual Q (X p P) (by linarith only [SQ,P.1])] at H
  linarith only [A,H]

end FranklV22YZB22K5UpperDerivative
#print axioms FranklV22YZB22K5UpperDerivative.cover_sound
#print axioms FranklV22YZB22K5UpperDerivative.extend_to_80
