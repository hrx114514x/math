import Suite.FranklV22YZLateOuterNumeratorBridge
import Suite.FranklV22YZEarlyActualJetSourceBridge

namespace FranklV22YZLateFirstOuterConfig
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZLateOuterNumerator
open FranklV22YZEarlyRawTransfer
open FranklV22YZLatePhysicalBinomialReserve (xiMixed)
open FranklV10MaskedCurvature (entropySlope)

def compareM : ℚ := 0.622
def compareTau : ℚ := 1.15135
def reciprocal : ℚ := 0.002

def αCode : Expr := db (ab (sb (ab T ν) A) (mix (xiE (1/4) .mean) (xiE (1/8) .mean))) T
def βCode : Expr := db β .mean
def areaCode : Expr := ab (mb Θ S) (mb (sb (c 1) Θ) (.sq S))
def slopeCode (V : Expr) := lb (db (sb (c 1) V) V)
def kCode : Expr := sb (sb (slopeCode (.sq S)) (slopeCode areaCode)) (c 0.014)
def δCode : Expr := db (mb (c 0.50) Θ) (mb (mb (sb (c 1) Θ) T) G)
def baseCode : Expr := sb
  (sb (mb G (sb kCode (.sq (c compareTau)))) (db (offsetE 0.001 .mean) (.sq .mean))) (c reciprocal)

noncomputable def trueIndependent : ℝ := (histPrice+xiMixed (compareM:ℝ))/sourceT
noncomputable def trueEntropyPrice : ℝ := beta/(compareM:ℝ)
noncomputable def trueK : ℝ :=
  entropySlope (sourceS*sourceS)-entropySlope (sourceθ*sourceS+(1-sourceθ)*(sourceS*sourceS))-0.014
noncomputable def trueDelta : ℝ := 0.50*sourceθ/((1-sourceθ)*sourceT*sourceΓ)
noncomputable def trueBase : ℝ :=
  sourceΓ*(trueK-(compareTau:ℝ)^2)-physicalOffset 0.001 (compareM:ℝ)/(compareM:ℝ)^2-(reciprocal:ℝ)

private theorem Es (m : ℝ) : realE m S=sourceS := by norm_num [realE,S,c,sourceS,Rat.cast_ofScientific]
private theorem Et (m : ℝ) : realE m T=sourceT := by norm_num [realE,T,c,sourceT,Rat.cast_ofScientific]
private theorem Eg (m : ℝ) : realE m G=sourceΓ := by
  change (↑(2:ℚ):ℝ) * realE m S-(↑(1:ℚ):ℝ)=_
  rw [Es]
  norm_num [sourceΓ]
private theorem Eθ (m : ℝ) : realE m Θ=sourceθ := by
  change ((↑(0.5:ℚ):ℝ)-(realE m S)^2)/(realE m S-(realE m S)^2)-(↑(0.014:ℚ):ℝ)=_
  rw [Es]
  norm_num [sourceθ,Rat.cast_ofScientific,pow_two]
private theorem Eν (m : ℝ) : realE m ν=sourceν := by
  change ((↑(0.03:ℚ):ℝ)*↑(1/4:ℚ)+(↑(0.97:ℚ):ℝ)*↑(1/8:ℚ))*
    ((↑(1:ℚ):ℝ)+realE m G)/realE m G-(↑(1:ℚ):ℝ)=_
  rw [Eg]
  norm_num [sourceν,Rat.cast_ofScientific]
private theorem EA (m : ℝ) : realE m A=sourceA := by
  change ((↑(0.03:ℚ):ℝ)*FranklV22ShiftEntropyConcave.h (↑(1/4:ℚ):ℝ)+
    (↑(0.97:ℚ):ℝ)*FranklV22ShiftEntropyConcave.h (↑(1/8:ℚ):ℝ))/log (↑(2:ℚ):ℝ)=_
  norm_num [sourceA,Rat.cast_ofScientific,bitEntropy_eq_bin,FranklV22ShiftLateScalar.h_eq_bin]
private theorem EX (a : ℚ) {m : ℝ} (A : 0≤a) (M : m∈Ioo (0:ℝ) 1) :
    realE m (xiE a .mean)=FranklV22YZLatePhysicalBinomialReserve.xi (a:ℝ) m := by
  rw [actual_xi_calculation (Rat.cast_nonneg.mpr A) M.1 M.2]
  simp only [xiE,ab,db,sb,mb,lb,c,realE,opR,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]
theorem alphaCode_exact : realE (compareM:ℝ) αCode=trueIndependent := by
  let m : ℝ := (compareM:ℝ)
  have hm : m∈Ioo (0:ℝ) 1 := by norm_num [m,compareM,Rat.cast_ofScientific]
  change (realE m T+realE m ν-realE m A+
    ((0.03:ℚ)*realE m (xiE (1/4) .mean)+(0.97:ℚ)*realE m (xiE (1/8) .mean)))/realE m T=_
  rw [Et,Eν,EA,EX (1/4) (by norm_num) hm,EX (1/8) (by norm_num) hm]
  norm_num [trueIndependent,histPrice,xiMixed,m,Rat.cast_ofScientific]

theorem betaCode_exact : realE (compareM:ℝ) βCode=trueEntropyPrice := rfl

private theorem slope_ratio {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    entropySlope p=log ((1-p)/p) := by
  unfold entropySlope
  rw [log_div (sub_pos.mpr P.2).ne' P.1.ne']

theorem kCode_exact : realE (compareM:ℝ) kCode=trueK := by
  let m : ℝ := (compareM:ℝ)
  have Z : realE m (.sq S)=sourceS*sourceS := by change (realE m S)^2=_; rw [Es,pow_two]
  have U : realE m areaCode=sourceθ*sourceS+(1-sourceθ)*(sourceS*sourceS) := by
    change realE m Θ*realE m S+((↑(1:ℚ):ℝ)-realE m Θ)*realE m (.sq S)=_
    rw [Eθ,Es,Z]
    norm_num
  unfold trueK
  rw [slope_ratio (by norm_num [sourceS] : sourceS*sourceS∈Ioo (0:ℝ) 1),
      slope_ratio (by norm_num [sourceS,sourceθ] :
        sourceθ*sourceS+(1-sourceθ)*(sourceS*sourceS)∈Ioo (0:ℝ) 1)]
  change log (((↑(1:ℚ):ℝ)-realE m (.sq S))/realE m (.sq S))-
    log (((↑(1:ℚ):ℝ)-realE m areaCode)/realE m areaCode)-(↑(0.014:ℚ):ℝ)=_
  rw [Z,U]
  norm_num [Rat.cast_ofScientific]

theorem deltaCode_exact : realE (compareM:ℝ) δCode=trueDelta := by
  let m : ℝ := (compareM:ℝ)
  change (↑(0.50:ℚ):ℝ)*realE m Θ/(((↑(1:ℚ):ℝ)-realE m Θ)*realE m T*realE m G)=_
  rw [Eθ,Et,Eg]
  norm_num [trueDelta,Rat.cast_ofScientific]

theorem baseCode_exact : realE (compareM:ℝ) baseCode=trueBase := by
  have P := physical_offset_exact (m:=(compareM:ℝ))
    (by norm_num [compareM,Rat.cast_ofScientific]) (by norm_num [compareM,Rat.cast_ofScientific]) 0.001
  change realE (compareM:ℝ) G*(realE (compareM:ℝ) kCode-(compareTau:ℝ)^2)-
    offset 0.001 (compareM:ℝ)/(compareM:ℝ)^2-(reciprocal:ℝ)=_
  rw [Eg,kCode_exact,P]
  simpa only [trueBase,Rat.cast_ofScientific]

def evalPointBox (e : Expr) : Option QInterval :=
  (jetE (liftSeeds (point compareM) 0) e).map Jet.val

theorem evalPointBox_sound (e : Expr) {Q : QInterval} (H : evalPointBox e=some Q) :
    Holds Q (realE (compareM:ℝ) e) := by
  unfold evalPointBox at H
  cases E : jetE (liftSeeds (point compareM) 0) e with
  | none => simp [E] at H
  | some J =>
    have F : J.val=Q := by simpa [E] using H
    rw [←F]
    exact (jetE_sound (fixed_seed (point_ok compareM) 0) _ E).1

def contained (e : Expr) (Q : QInterval) : Bool :=
  match evalPointBox e with
  | none => false
  | some B => decide (Q.lo≤B.lo ∧ B.hi≤Q.hi)

theorem contained_sound {e : Expr} {Q : QInterval} (H : contained e Q=true) :
    Holds Q (realE (compareM:ℝ) e) := by
  unfold contained at H
  cases E : evalPointBox e with
  | none => simp [E] at H
  | some B =>
    rw [E] at H
    obtain ⟨a,b⟩ := of_decide_eq_true H
    have D := evalPointBox_sound e E
    exact ⟨(Rat.cast_le.mpr a).trans D.1,D.2.trans (Rat.cast_le.mpr b)⟩

def αI : QInterval := ⟨1.0003363,1.0003364⟩
def βI : QInterval := ⟨1.8986869,1.8986870⟩
def kI : QInterval := ⟨0.48964338,0.48964340⟩
def δI : QInterval := ⟨0.25305186,0.25305187⟩
def baseI : QInterval := ⟨-0.234955, -0.234953⟩

theorem actual_first_config_from_closed_directed_results
    (a : contained αCode αI=true) (b : contained βCode βI=true)
    (k : contained kCode kI=true) (d : contained δCode δI=true)
    (p : contained baseCode baseI=true) :
    Holds αI trueIndependent ∧ Holds βI trueEntropyPrice ∧ Holds kI trueK ∧
      Holds δI trueDelta ∧ Holds baseI trueBase := by
  exact ⟨alphaCode_exact ▸ contained_sound a, betaCode_exact ▸ contained_sound b,
    kCode_exact ▸ contained_sound k,deltaCode_exact ▸ contained_sound d,
    baseCode_exact ▸ contained_sound p⟩

end FranklV22YZLateFirstOuterConfig
#print axioms FranklV22YZLateFirstOuterConfig.actual_first_config_from_closed_directed_results
