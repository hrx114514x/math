import Suite.FranklV22YZB23K7DirectProgram
import Suite.FranklV22YZFastJet
import Suite.FranklV22YZLateActualRateBranchJet
namespace FranklV22YZB23K7LowCompact
open Set Real
open FranklV22YZIntervals
open FranklV22YZEarlyActualJet (rmul rmul_ok)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
open FranklV22YZLateActualRateBranchJet (sqrtI sqrtI_sound)
open FranklV22YZB23K7DirectProgram
open FranklV22YZB23K6ActualU2 (gE val_g L0)
open FranklV22YZB23K6CommonCurvature (U)
open FranklV22YZB23K6CommonBranch (common g)
open FranklV22YZB23K6Reciprocal (R)
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB20ActualCommon
open FranklV22YZB20Monotone (common_lower_formula)
open FranklV22YZB20ExactContact (contact_le_actual_cutoff)
open FranklV22YZB20CommonHinge (kfun_bitEntropy commonPrice)
open FranklV22ShiftKernelJensen (kfun)
open FranklV22YZB20UpperCrossing (upperCrossing)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB18LiteralIdentity (dh)
open FranklV22YZLateS30RawAccount (originalK originalL)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterNumerator (A0_antitone_actual)
open FranklV22YZB21K3Mean (E val c q m s)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZB23K6ActualMomentFull (original_w_bounds)
open FranklV22YZB21K2Whole (original_K2_full_base_slice)
open FranklV22YZB21ActualTwoRateFormula (S2)
set_option maxHeartbeats 2200000

theorem common_below_fit {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : 0<x) (XQ : x≤q) :
    common q x=min (2*√(g q)*√(g x))
      (2/sourceS*√(sourceS^2*g q-0.09*dh)*√(g x)+dh/sourceS) := by
  have S : sourceS∈Icc (0.6112:ℝ) 0.640 := by norm_num [sourceS]
  have Q0 : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,by linarith [Q.2]⟩
  have SQ : sourceS≤q := by norm_num [sourceS]; linarith [Q.1]
  have S0 : 0<sourceS := by norm_num [sourceS]
  obtain ⟨TP,TM,TE,TL,TF⟩ := actual_common_root_parameters S Q0 SQ
  have Q' : q∈Icc (0:ℝ) 1 := ⟨X.le.trans XQ,by linarith [Q.2]⟩
  have QP := contact_le_actual_cutoff Q' (by simpa only [pow_two] using TF)
  have QM := contact_le_actual_cutoff Q' (by simpa only [pow_two] using TL.le.trans TF)
  have GQ : 0<g q := by
    change 0<sourceS*√(g q) at TP
    exact sqrt_pos.mp (pos_of_mul_pos_right TP S0.le)
  have GX : 0<g x := by
    have X1 : x∈Ioo (0:ℝ) 1 := ⟨X,XQ.trans_lt (by linarith [Q.2])⟩
    have Q1 : q∈Ioo (0:ℝ) 1 := ⟨X.trans_le XQ,by linarith [Q.2]⟩
    have B := A0_antitone_actual (FranklV22YZB23K7Direct.square_legal X1)
      (FranklV22YZB23K7Direct.square_legal Q1) (pow_le_pow_left₀ X.le XQ 2)
    unfold g at GQ ⊢
    linarith only [B,GQ]
  have E : kfun originalK (x*x)=x^2*g x := by
    rw [kfun_bitEntropy,←pow_two]
    unfold g A0
    field_simp [X.ne']
    <;> ring
  have E' : √(kfun originalK (x*x))=x*√(g x) := by
    rw [E,sqrt_mul (sq_nonneg _),sqrt_sq X.le]
  have Tm : tminus sourceS q=√(sourceS^2*g q-0.09*dh) := by
    unfold tminus
    change √((sourceS*√(g q))^2-dh*0.09)=_
    rw [mul_pow,sq_sqrt GQ.le,mul_comm dh]
  unfold common commonKernel commonPrice FranklV22ShiftKernelGlue.minorant
  rw [if_pos (XQ.trans QP),if_pos (XQ.trans QM),E',Tm]
  have V : 0<sourceS*x := mul_pos S0 X
  rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr V.le)]
  congr 1
  · change (2*(sourceS*√(g q))*(x*√(g x))-(sourceS*√(g q))^2+(sourceS*√(g q))^2)*(sourceS*x)⁻¹=_
    field_simp [S0.ne',X.ne']
    <;> ring
  · field_simp [S0.ne',X.ne']
    <;> ring

def minI (A B : QInterval) : QInterval := ⟨min A.lo B.lo,min A.hi B.hi⟩
theorem minI_ok {A B : QInterval} {a b : ℝ} (HA : Holds A a) (HB : Holds B b) :
    Holds (minI A B) (min a b) := by
  exact ⟨by simpa [minI] using min_le_min HA.1 HB.1,by simpa [minI] using min_le_min HA.2 HB.2⟩

def coTerm := FranklV22YZB21K3Mean.div (c 2) s
def dhTerm := FranklV22YZB21K3Mean.div de s
open FranklV22YZEarlyActualJet (rmul rmul_ok)

def box (X Q : QInterval) : Option QInterval := do
  let A ← fastCentered Ue X Q
  let RV ← fastCentered Re X Q
  if RV.lo≤0 then none else
    let VV ← fastCentered Ve X Q
    let W ← fastCentered we X Q
    let T ← (fastCentered (gE q) X Q).bind sqrtI
    let Z ← (fastCentered (gE m) X Q).bind sqrtI
    let N ← (fastCentered re X Q).bind sqrtI
    let D ← fastCentered dhTerm X Q
    let C ← fastCentered coTerm X Q
    let LC ← fastCentered L0 X Q
    let B := minI (rmul (rmul (point 2) T) Z) (add (rmul (rmul C N) Z) D)
    return add (sub (add (add (point 0.000075) A) (rmul LC B)) (FranklV22YZIntervals.div (rmul W VV) RV))
      (rmul (point 0.000010) RV)

theorem sqrtCentered_sound (e : E) {X Q Y : QInterval} {q x : ℝ}
    (F : (fastCentered e X Q).bind sqrtI=some Y) (XH : Holds X x) (QH : Holds Q q) :
    Holds Y (sqrt (val x q e)) := by
  cases E : fastCentered e X Q with
  | none => simp [E] at F
  | some A => exact sqrtI_sound (fastCentered_sound e X Q E XH QH) (by simpa [E] using F)

theorem box_sound {X Q J : QInterval} {q x : ℝ} (E : box X Q=some J)
    (XH : Holds X x) (QH : Holds Q q) (QR : q∈Icc (0.629:ℝ) 0.700)
    (XP : 0<x) (XQ : x≤q) :
    Holds J (0.000075+U q x-w q*V q x/R q x+0.000010*R q x) := by
  unfold box at E
  obtain ⟨A,EA,T⟩ := Option.bind_eq_some_iff.mp E
  obtain ⟨D,ED,T⟩ := Option.bind_eq_some_iff.mp T
  by_cases K : D.lo≤0
  · simp [K] at T
  rw [if_neg K] at T
  obtain ⟨B,EB,T⟩ := Option.bind_eq_some_iff.mp T
  obtain ⟨W,EW,T⟩ := Option.bind_eq_some_iff.mp T
  obtain ⟨TG,ET,T⟩ := Option.bind_eq_some_iff.mp T
  obtain ⟨ZG,EZ,T⟩ := Option.bind_eq_some_iff.mp T
  obtain ⟨NG,EN,T⟩ := Option.bind_eq_some_iff.mp T
  obtain ⟨DH,EH,T⟩ := Option.bind_eq_some_iff.mp T
  obtain ⟨C,EC,T⟩ := Option.bind_eq_some_iff.mp T
  obtain ⟨LC,EL,T⟩ := Option.bind_eq_some_iff.mp T
  have QR' : q∈Icc (0.629:ℝ) 0.800 := ⟨QR.1,by linarith [QR.2]⟩
  have XX : x∈Ioo (0:ℝ) 1 := ⟨XP,XQ.trans_lt (by linarith [QR.2])⟩
  have HA := fastCentered_sound Ue X Q EA XH QH
  have HD := fastCentered_sound Re X Q ED XH QH
  have HB := fastCentered_sound Ve X Q EB XH QH
  have HW := fastCentered_sound we X Q EW XH QH
  have HT := sqrtCentered_sound (gE FranklV22YZB21K3Mean.q) ET XH QH
  have HZ := sqrtCentered_sound (gE m) EZ XH QH
  have HN := sqrtCentered_sound re EN XH QH
  have HH := fastCentered_sound dhTerm X Q EH XH QH
  have HC := fastCentered_sound coTerm X Q EC XH QH
  have HL := fastCentered_sound L0 X Q EL XH QH
  rw [val_Ue QR' XX] at HA
  rw [val_Re] at HD
  rw [val_Ve QR' XX] at HB
  rw [val_we] at HW
  rw [val_g] at HT HZ
  rw [val_re] at HN
  rw [val_L0] at HL
  have DHv : val x q dhTerm=dh/sourceS := by
    simp only [dhTerm,FranklV22YZB21K3Mean.div,val,opR,val_de,s,c]
    norm_num [sourceS,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  have Cv : val x q coTerm=2/sourceS := by
    norm_num [coTerm,FranklV22YZB21K3Mean.div,val,opR,s,c,sourceS,Rat.cast_ofScientific,Rat.cast_div]
  rw [DHv] at HH
  rw [Cv] at HC
  change Holds TG (sqrt (g q)) at HT
  change Holds ZG (sqrt (g x)) at HZ
  have P : Holds (rmul (rmul (point 2) TG) ZG) (2*√(g q)*√(g x)) := by
    exact_mod_cast (rmul_ok (rmul_ok (point_ok (2:ℚ)) HT) HZ)
  have P' := add_ok (rmul_ok (rmul_ok HC HN) HZ) HH
  have M := minI_ok P P'
  rw [←common_below_fit QR XP XQ] at M
  have F := add_ok (sub_ok (add_ok (add_ok (point_ok 0.000075) HA) (rmul_ok HL M))
    (div_ok (rmul_ok HW HB) HD (lt_of_not_ge K))) (rmul_ok (point_ok 0.000010) HD)
  have JT := Option.some.inj T
  rw [←JT]
  convert F using 1
  norm_num [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat]
  ring

end FranklV22YZB23K7LowCompact
#print axioms FranklV22YZB23K7LowCompact.box_sound

