import Suite.FranklV22YZB22K5ActualRightCollar
import Suite.FranklV22YZB22K5UpperDirectDerivative
import Suite.FranklV22YZLatePhysicalBinomialReserve

namespace FranklV22YZB22K5HighTail095Entropy
open Real Set
open FranklV22YZB22K5EntropyContact (GH5 D D1 D_at_one lambda5)
open FranklV22YZB22Support (ell baseG slopeG exact_right_envelope)
open FranklV22YZB18ActualCountEnvelope (φ)
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZB19EdgeDerivative (edgeW edgeV edgeV_eq)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZB39ActualSlope (G anchored)
open FranklV22YZB22K5OffContact (actual_edge_above_fit)
open FranklV22YZB22K5Endpoint (actual_K5_right_collar)
open FranklV22YZEarlyRawTransfer (sourceS sourceA sourceA_nonneg)
open FranklV22YZLatePhysicalBinomialReserve (actual_sourceA_lt_058)
open FranklV10MaskedConstants (bitEntropy)
open FranklV10Coupling (entropyTerm)
open FranklV22YZPlaneIntervals (h_closed_interval_bounds)
open FranklV22ShiftRatEntropy (Hhi valid bounded_h)
open FranklV22ShiftRatLogFast (directed_fast_log)
set_option maxHeartbeats 2100000

theorem log_tail_lower {δ : ℝ} (D : 0<δ) (B : δ≤0.05) : (2.99:ℝ)< -log δ := by
  have C : FranklV22ShiftRatLogFast.fastHi (0.05:ℚ) < (-2.99:ℚ) := by native_decide
  have F := (directed_fast_log (0.05:ℚ) (by norm_num) (by native_decide)).2
  have G : (FranklV22ShiftRatLogFast.fastHi (0.05:ℚ):ℝ)<(-2.99:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr C
  have H : log δ≤log (0.05:ℝ) := log_le_log D B
  have FH : log (0.05:ℝ)<(-2.99:ℝ) := by
    exact (show log (0.05:ℝ)≤(FranklV22ShiftRatLogFast.fastHi (0.05:ℚ):ℝ) from by
      simpa only [Rat.cast_ofScientific] using F).trans_lt G
  linarith only [H,FH]

theorem near_one_entropy_upper {v : ℝ} (L : (0.987:ℝ)≤v) (R : v≤1) :
    bitEntropy v≤(0.071:ℝ) := by
  have F : Hhi (0.987:ℚ)<(0.071:ℚ) := by native_decide
  have V : valid (0.987:ℚ) := by native_decide
  have G : (Hhi (0.987:ℚ):ℝ)<(0.071:ℝ) := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr F
  have B := (h_closed_interval_bounds (0.987:ℝ) v 1 (by norm_num) L R le_rfl).2
  rw [if_neg (by norm_num : ¬(1:ℝ)≤1/2),if_pos (by norm_num : (1/2:ℝ)≤0.987)] at B
  have H : FranklV22ShiftEntropyConcave.h (0.987:ℝ)≤(Hhi (0.987:ℚ):ℝ) := by
    simpa only [Rat.cast_ofScientific] using (bounded_h _ V).2
  have EQ (t : ℝ) : FranklV22ShiftEntropyConcave.h t=bitEntropy t := by
    rw [FranklV22ShiftLateScalar.h_eq_bin, ←FranklV22YZEarlyRawTransfer.bitEntropy_eq_bin]
  rw [←EQ v]
  have C : FranklV22ShiftEntropyConcave.h v ≤ FranklV22ShiftEntropyConcave.h (0.987:ℝ) := by
    exact B
  exact C.trans (H.trans G.le)

theorem entropy_scaled_lower {δ z : ℝ}
    (D : 0<δ) (Z : 0<z) (M : δ*z<1) :
    δ*z*(-log δ+(1-δ*z)+(1-z))≤bitEntropy (1-δ*z) := by
  have E : 0<1-δ*z := sub_pos.mpr M
  have T : 0≤δ*z := mul_nonneg D.le Z.le
  have A := mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos E) (neg_nonpos.mpr E.le)
  have B := mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos Z) (neg_nonpos.mpr T)
  unfold bitEntropy entropyTerm
  rw [show 1-(1-δ*z)=δ*z by ring, log_mul D.ne' Z.ne']
  nlinarith only [A,B]

theorem site_scaled_lower {δ v a : ℝ}
    (D : 0<δ) (Db : δ≤0.05) (VL : 0.987≤v) (VU : v≤1)
    (AL : 1/8≤a) (AU : a≤1/4) :
    δ*(1-a)*(-log δ+1.073375)≤bitEntropy (1-δ*(1-a*v)) := by
  have va : 0≤v := by linarith only [VL]
  have aa : 0≤a := by linarith only [AL]
  have Z0 : 1-a≤1-a*v := by
    linarith only [mul_le_mul_of_nonneg_left VU aa]
  have Z1 : 1-a*v≤1 := by linarith only [mul_nonneg aa va]
  have Zp : 0<1-a*v := by linarith only [AU,Z0]
  have ED : δ*(1-a*v)≤δ := by simpa using mul_le_mul_of_nonneg_left Z1 D.le
  have E : δ*(1-a*v)<1 := ED.trans_lt (Db.trans_lt (by norm_num))
  have A : (0.123375:ℝ)≤a*v := by
    have B := mul_le_mul AL VL (by norm_num : (0:ℝ)≤0.987) aa
    norm_num at B ⊢
    exact B
  have B : (1.073375:ℝ)≤(1-δ*(1-a*v))+(1-(1-a*v)) := by
    linarith only [ED,Db,A]
  have H : (2.99:ℝ)< -log δ := log_tail_lower D Db
  have V : 0≤-log δ+1.073375 := by linarith only [H]
  calc
    δ*(1-a)*(-log δ+1.073375)≤δ*(1-a*v)*(-log δ+1.073375) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Z0 D.le) V
    _≤δ*(1-a*v)*(-log δ+(1-δ*(1-a*v))+(1-(1-a*v))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg D.le Zp.le)
      linarith only [B]
    _≤_ := entropy_scaled_lower D Zp E

theorem edge_W_lower {p l : ℝ} (P : p∈Ico (0.95:ℝ) 1) (L : 0≤l) :
    (1-p)*(0.87125*(-log (1-p)+1.073375)-0.04118-l)≤edgeW l p := by
  let d := 1-p
  let v := 2*√p/(1+√p)
  have D : 0<d := by dsimp [d]; linarith only [P.2]
  have Db : d≤0.05 := by dsimp [d]; linarith only [P.1]
  have I : p∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.95).trans_le P.1,P.2⟩
  have up : √p<1 := by simpa using (sqrt_lt_sqrt I.1.le I.2)
  have u0 : 0≤√p := sqrt_nonneg _
  have up0 : (0.9745:ℝ)≤√p := by
    have H := sqrt_le_sqrt ((by norm_num : (0.9745:ℝ)^2≤0.95).trans P.1)
    simpa only [sqrt_sq (by norm_num : (0:ℝ)≤0.9745)] using H
  have V1 : v≤1 := by
    dsimp [v]
    apply (div_le_iff₀ (by positivity : 0<1+√p)).mpr
    linarith only [up]
  have V0 : (0.987:ℝ)≤v := by
    dsimp [v]
    apply (le_div_iff₀ (by positivity : 0<1+√p)).mpr
    linarith only [up0]
  have EV : edgeV p=v := edgeV_eq I
  have TE : edge p=d*v := by
    change edge p/(1-p)=v at EV
    have H := (div_eq_iff (sub_pos.mpr I.2).ne').mp EV
    simpa only [d,mul_comm] using H
  have HA : sourceA*bitEntropy v ≤ (0.04118:ℝ) := by
    have W := mul_le_mul_of_nonneg_left (near_one_entropy_upper V0 V1) sourceA_nonneg
    have B := mul_le_mul_of_nonneg_right actual_sourceA_lt_058.le (by norm_num : (0:ℝ)≤0.071)
    norm_num at W B ⊢
    exact W.trans B
  have H4 := site_scaled_lower D Db V0 V1 (a:=(1/4:ℝ)) (by norm_num) (by norm_num)
  have H8 := site_scaled_lower D Db V0 V1 (a:=(1/8:ℝ)) (by norm_num) (by norm_num)
  rw [show 1-d*(1-(1/4:ℝ)*v)=p+(1/4)*edge p by rw [TE]; dsimp [d]; ring] at H4
  rw [show 1-d*(1-(1/8:ℝ)*v)=p+(1/8)*edge p by rw [TE]; dsimp [d]; ring] at H8
  have A := mul_le_mul_of_nonneg_left H4 (by norm_num : (0:ℝ)≤0.03)
  have B := mul_le_mul_of_nonneg_left H8 (by norm_num : (0:ℝ)≤0.97)
  have C : l*v≤l := by simpa only [mul_one] using mul_le_mul_of_nonneg_left V1 L
  have Dcost := mul_le_mul_of_nonneg_left HA D.le
  have Ecost := mul_le_mul_of_nonneg_left C D.le
  unfold edgeW W K0
  change d*(0.87125*(-log d+1.073375)-0.04118-l)≤
    0.03*bitEntropy (p+(1/4)*edge p)+0.97*bitEntropy (p+(1/8)*edge p)-
      sourceA*(d*bitEntropy (edgeV p))-l*edge p
  rw [EV,TE]
  rw [TE] at A B
  calc
    d*(0.87125*(-log d+1.073375)-0.04118-l) =
        0.03*(d*(1-1/4)*(-log d+1.073375))+
          0.97*(d*(1-1/8)*(-log d+1.073375))-(d*0.04118+d*l) := by ring
    _ ≤ 0.03*bitEntropy (p+1/4*(d*v))+0.97*bitEntropy (p+1/8*(d*v))-
        (d*(sourceA*bitEntropy v)+d*(l*v)) :=
      sub_le_sub (add_le_add A B) (add_le_add Dcost Ecost)
    _ = _ := by ring

theorem actual_K5_high_tail_095_with_constants {p q : ℝ}
    (P : p∈Icc (0.95:ℝ) 1) (Q : q∈Icc (0.700:ℝ) 0.800)
    (L : 0≤ell q) (S : slopeG q+lambda5 q*D1 (q^2)≤0)
    (F : 0<0.87125*(2.99+1.073375)-0.04118-ell q-φ (ell q) 0-
         lambda5 q*2.99+(slopeG q+lambda5 q*D1 (q^2))) :
    GH5 q p < G sourceS q p := by
  rcases eq_or_lt_of_le P.2 with Z|Z
  · rw [Z]
    exact actual_K5_right_collar (by norm_num) Q
  have P' : p∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.95).trans_le P.1,Z⟩
  have Zq : 0≤q := by linarith [Q.1]
  have QP : q^2≤p := by
    have B := (sq_le_sq₀ Zq (by norm_num : (0:ℝ)≤0.800)).mpr Q.2
    linarith only [B,P.1]
  let d := 1-p
  let T := -log d
  let shift := slopeG q+lambda5 q*D1 (q^2)
  have DP : 0<d := sub_pos.mpr Z
  have DU : d≤0.05 := by dsimp [d]; linarith only [P.1]
  have TP : (2.99:ℝ)<T := log_tail_lower DP DU
  have LL : lambda5 q≤0.73 := by unfold lambda5; linarith [Q.2]
  have SL : shift≤p*shift := by simpa only [one_mul] using mul_le_mul_of_nonpos_right P.2 S
  have Hf : 0<0.87125*(T+1.073375)-0.04118-ell q-φ (ell q) 0-lambda5 q*T+p*shift := by
    have G : 0≤((0.87125:ℝ)-lambda5 q)*(T-2.99) :=
      mul_nonneg (by linarith only [LL]) (sub_nonneg.mpr TP.le)
    change 0<0.87125*(2.99+1.073375)-0.04118-ell q-φ (ell q) 0-
      lambda5 q*2.99+shift at F
    have B : 0≤p*shift-shift := sub_nonneg.mpr SL
    calc
      0 < (0.87125*(2.99+1.073375)-0.04118-ell q-φ (ell q) 0-lambda5 q*2.99+shift)+
          ((0.87125-lambda5 q)*(T-2.99)+(p*shift-shift)) :=
        add_pos_of_pos_of_nonneg F (add_nonneg G B)
      _ = _ := by ring
  have Wp : d*(0.87125*(T+1.073375)-0.04118-ell q)≤edgeW (ell q) p :=
    edge_W_lower ⟨P.1,Z⟩ L
  have HG1 : GH5 q 1 < G sourceS q 1 := actual_K5_right_collar (by norm_num) Q
  have PA : 0<edgeW (ell q) p-d*φ (ell q) 0-d*lambda5 q*T+d*p*shift := by
    have E : edgeW (ell q) p-d*φ (ell q) 0-d*lambda5 q*T+d*p*shift =
        d*(0.87125*(T+1.073375)-0.04118-ell q-φ (ell q) 0-lambda5 q*T+p*shift) +
          (edgeW (ell q) p-d*(0.87125*(T+1.073375)-0.04118-ell q)) := by ring
    rw [E]
    exact add_pos_of_pos_of_nonneg (mul_pos DP Hf) (sub_nonneg.mpr Wp)
  have H : p*(G sourceS q p-GH5 q p-(G sourceS q 1-GH5 q 1)) =
      edgeW (ell q) p-d*φ (ell q) 0-d*lambda5 q*T+d*p*shift := by
    unfold G anchored GH5
    change p*((φ (ell q) p-φ (ell q) 0)/p-_-
      ((φ (ell q) 1-φ (ell q) 0)/1-_))=_
    rw [actual_edge_above_fit Q P' QP,exact_right_envelope,D_at_one]
    have HH : D p=1+(1-p)*log (1-p)/p := by
      unfold D
      rw [if_neg P'.1.ne']
    rw [HH]
    dsimp [d,T,shift]
    field_simp [P'.1.ne']
    <;> ring
  rw [←H] at PA
  have E := pos_of_mul_pos_right PA P'.1.le
  linarith only [HG1,E]
end FranklV22YZB22K5HighTail095Entropy
#print axioms FranklV22YZB22K5HighTail095Entropy.edge_W_lower
#print axioms FranklV22YZB22K5HighTail095Entropy.actual_K5_high_tail_095_with_constants
