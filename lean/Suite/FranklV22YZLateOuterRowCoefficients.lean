import Suite.FranklV22YZLateFirstOuterConfig
import Suite.FranklV22YZLateOuterMeanTransport

namespace FranklV22YZLateOuterRowCoefficients
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualJetSourceBridge (liftSeeds fixed_seed)
open FranklV22YZEarlyActualJetProgram (opR)
open FranklV22YZLateOuterNumerator
open FranklV22YZEarlyRawTransfer
open FranklV22YZLatePhysicalBinomialReserve (xiMixed)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateFirstOuterConfig

structure Row where
  m : ℚ
  tau : ℚ
  eta : ℚ
  allowance : ℚ

structure RowI where
  nA : QInterval
  nB : QInterval
  nK : QInterval
  nD : QInterval
  nBase : QInterval

def rowBaseCode (r : Row) : Expr :=
  sb (sb (mb G (sb kCode (.sq (c r.tau)))) (db (offsetE r.allowance .mean) (.sq .mean))) (c r.eta)

def evalRowPoint (m : ℚ) (e : Expr) : Option QInterval :=
  (jetE (liftSeeds (point m) 0) e).map Jet.val

def rowIntervals (r : Row) : Option RowI := do
  let ea ← evalRowPoint r.m αCode
  let eb ← evalRowPoint r.m βCode
  let ek ← evalRowPoint r.m kCode
  let ed ← evalRowPoint r.m δCode
  let ep ← evalRowPoint r.m (rowBaseCode r)
  return ⟨ea,eb,ek,ed,ep⟩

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

theorem alphaCode_at {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) : realE m αCode=indepWeight m := by
  change (realE m T+realE m ν-realE m A+
    ((0.03:ℚ)*realE m (xiE (1/4) .mean)+(0.97:ℚ)*realE m (xiE (1/8) .mean)))/realE m T=_
  rw [Et,Eν,EA,EX (1/4) (by norm_num) hm,EX (1/8) (by norm_num) hm]
  norm_num [indepWeight,histPrice,xiMixed,Rat.cast_ofScientific]


theorem rowBaseCode_exact (r : Row) (m : ℝ) : realE m (rowBaseCode r) =
    sourceΓ*(trueK-(r.tau:ℝ)^2)-offset r.allowance m/m^2-(r.eta:ℝ) := by
  change realE m G*(realE m kCode-(r.tau:ℝ)^2)-offset r.allowance m/m^2-(r.eta:ℝ)=_
  rw [Eg,show realE m kCode=realE (compareM:ℝ) kCode from rfl,kCode_exact]

theorem evalRowPoint_sound (m : ℚ) (e : Expr) {Q : QInterval} (H : evalRowPoint m e=some Q) :
    Holds Q (realE (m:ℝ) e) := by
  unfold evalRowPoint at H
  cases E : jetE (liftSeeds (point m) 0) e with
  | none => simp [E] at H
  | some J =>
    have F : J.val=Q := by simpa [E] using H
    rw [←F]
    exact (jetE_sound (fixed_seed (point_ok m) 0) _ E).1

theorem rowIntervals_actual_sound (r : Row) (M : (r.m:ℝ)∈Set.Ioo 0 1)
    {P : RowI} (H : rowIntervals r=some P) :
    Holds P.nA (indepWeight (r.m:ℝ)) ∧ Holds P.nB (beta/(r.m:ℝ)) ∧
      Holds P.nK trueK ∧ Holds P.nD trueDelta ∧
      Holds P.nBase (sourceΓ*(trueK-(r.tau:ℝ)^2)-offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2-(r.eta:ℝ)) := by
  unfold rowIntervals at H
  cases ha : evalRowPoint r.m αCode <;> simp [ha, Option.bind] at H
  rename_i ia
  cases hb : evalRowPoint r.m βCode <;> simp [hb, Option.bind] at H
  rename_i ib
  cases hk : evalRowPoint r.m kCode <;> simp [hk, Option.bind] at H
  rename_i ik
  cases hd : evalRowPoint r.m δCode <;> simp [hd, Option.bind] at H
  rename_i id
  cases he : evalRowPoint r.m (rowBaseCode r) <;> simp [he, Option.bind] at H
  obtain rfl := H
  exact ⟨alphaCode_at M ▸ evalRowPoint_sound r.m _ ha,evalRowPoint_sound r.m _ hb,
    kCode_exact ▸ evalRowPoint_sound r.m _ hk,deltaCode_exact ▸ evalRowPoint_sound r.m _ hd,
    rowBaseCode_exact r (r.m:ℝ) ▸ evalRowPoint_sound r.m _ he⟩

end FranklV22YZLateOuterRowCoefficients
#print axioms FranklV22YZLateOuterRowCoefficients.rowIntervals_actual_sound
