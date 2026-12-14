import Suite.FranklHeldOrientationBinomialTiltFourMoment
import Suite.FranklV22YZBernoulliFenchel
import Suite.FranklV22YZEndpointSharpActual

namespace FranklHeldOrientationBinomialTiltEight
open Real Set Finset
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

def seedQ (p : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then (1-p)^2 else if i=1 then 2*p*(1-p) else p^2

def seedBit (i : Fin 3) : ℝ := if i=0 then 0 else if i=1 then 7/8 else 1

def outRate (p : ℝ) : ℝ := (7/8)*seedQ p 1+seedQ p 2

theorem seed_pos (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) (i : Fin 3) :
    0<seedQ p i := by
  have pp : 0<p := hp.1
  have h : 0<1-p := sub_pos.mpr hp.2
  fin_cases i <;> norm_num [seedQ,Fin.ext_iff] <;> positivity

theorem out_rate_box (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) : outRate p ∈ Ioo (0:ℝ) 1 := by
  have pp : 0<p := hp.1
  have pm : p<1 := hp.2
  have h : 0<1-p := sub_pos.mpr pm
  have d : 0<(1-p)^2+(1/4)*p*(1-p) := by positivity
  norm_num [outRate,seedQ,Fin.ext_iff]
  constructor
  · positivity
  · linarith only [show (7/8:ℝ)*(2*p*(1-p))+p^2=1-((1-p)^2+(1/4)*p*(1-p)) by ring,d]


theorem actual_zero_unlogged_moment_eight (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) :
    ((1-p)^2)^7 ≤ (1-outRate p)^8 := by
  let u := p/(1-p)
  have E : p=u/(1+u) := by
    dsimp [u]
    have hp' : (1-p)≠0 := sub_ne_zero.mpr hp.2.ne'
    field_simp [hp'] <;> ring
  have U : 0≤u := div_nonneg hp.1.le (sub_pos.mpr hp.2).le
  let C := 8*(1+u)^2
  have S : 0<C := by dsimp [C]; positivity
  have PA : (1-p)^2=8/C := by
    rw [E]
    dsimp [C]
    have z : 1+u≠0 := by positivity
    field_simp [z] <;> ring
  have PB : 1-outRate p=(8+2*u)/C := by
    rw [E]
    norm_num [outRate,seedQ,Fin.ext_iff]
    dsimp [C]
    have z : 1+u≠0 := by positivity
    field_simp [z] <;> ring
  have H : C*(8:ℝ)^7≤(8+2*u)^8 := by
    apply sub_nonneg.mp
    dsimp [C]
    rw [show (8+2*u)^8-8*(1+u)^2*(8:ℝ)^7=
      12582912*u^2+14680064*u^3+4587520*u^4+917504*u^5+
      114688*u^6+8192*u^7+256*u^8 by ring]
    positivity
  rw [PA,PB,div_pow,div_pow]
  apply (div_le_div_iff₀ (pow_pos S _) (pow_pos S _)).2
  rw [show (8:ℝ)^7*C^8=(C*8^7)*C^7 by ring]
  exact mul_le_mul_of_nonneg_right H (pow_nonneg S.le _)

theorem actual_source_log_moment_eight (p t : ℝ) (hp : p∈Ioo (0:ℝ) 1) :
    (7/8:ℝ)*log (∑ i,seedQ p i * exp ((t/(7/8))*seedBit i)) ≤
      log (1-outRate p+outRate p*exp t) := by
  let q := seedQ p
  let f (r : ℝ) (i : Fin 3) := t/r * (if i=0 then 0 else if i=1 then r else 1)
  let os (r : ℝ) := r*q 1+q 2
  let Z := @FranklV22YZEndpointGibbs.Z (Fin 3) _
  let E := @FranklV22YZEndpointGibbs.E (Fin 3) _
  let KL := @FranklV22YZEndpointGibbs.KL (Fin 3) _
  let z := Z q (f (7/8))
  have zP : 0<z := by
    unfold z Z FranklV22YZEndpointGibbs.Z
    exact sum_pos (fun i _ => mul_pos (seed_pos p hp i) (exp_pos _)) (by simp)
  let P (i : Fin 3) := q i* exp (f (7/8) i)/z
  have pp : ∀ i,0≤P i := fun i=> (div_pos (mul_pos (seed_pos p hp i) (exp_pos _)) zP).le
  have pT : ∑ i,P i=1 := by
    unfold P
    rw [←sum_div]
    exact div_self zP.ne'
  have sharp : E P (f (7/8)) = log z + KL P q := by
    have H := FranklV22YZReferenceCount.actual_count_gibbs P q (fun i=>exp (f (7/8) i)) z
      zP pT (fun i _=>seed_pos p hp i) (fun _ _=>exp_pos _)
    simp only [log_exp] at H
    change E P (f (7/8)) = log z + KL P q - KL P P at H
    have iz : KL P P=0 := by simp [KL,FranklV22YZEndpointGibbs.KL]
    linarith only [H,iz]
  have hE (r : ℝ) (hr : r≠0) : r*E P (f r) = t*(r*P 1+P 2) := by
    unfold E FranklV22YZEndpointGibbs.E
    rw [Fin.sum_univ_three]
    simp only [show f r 0=0 by simp [f], show f r 1=t/r*r by rfl, show f r 2=t/r*1 by rfl]
    field_simp [hr]
    <;> ring
  have h4 := FranklV22YZEndpointGibbs.log_moment_bound P q (f (3/4)) pp pT (seed_pos p hp)
  have h1 := FranklV22YZEndpointGibbs.log_moment_bound P q (f 1) pp pT (seed_pos p hp)
  let B (r : ℝ) := 1-os r+os r*exp t
  have h4' : (3/4:ℝ)*log (Z q (f (3/4))) ≤ log (B (3/4)) := by
    exact FranklHeldOrientationBinomialTiltFour.actual_source_log_moment_four p t hp
  have w1 : (1-p)^2+2*p*(1-p)+p^2=1 := by ring
  have h1' : Z q (f 1)=B 1 := by
    unfold Z FranklV22YZEndpointGibbs.Z
    rw [Fin.sum_univ_three]
    have Q0 : q 0=(1-p)^2 := rfl
    have Q1 : q 1=2*p*(1-p) := rfl
    have Q2 : q 2=p^2 := rfl
    have F0 : f 1 0=0 := by simp [f]
    have F1 : f 1 1=t := by change t/1*1=t; ring
    have F2 : f 1 2=t := by change t/1*1=t; ring
    simp only [F0,F1,F2,exp_zero,B,os,Q0,Q1,Q2]
    ring
  have b4 : 0<B (3/4) :=
    FranklV22YZBernoulliFenchel.z_pos (FranklHeldOrientationBinomialTiltFour.out_rate_box p hp) t
  have b1 : 0<B 1 := by
    rw [←h1']
    unfold Z FranklV22YZEndpointGibbs.Z
    exact sum_pos (fun i _=>mul_pos (seed_pos p hp i) (exp_pos _)) (by simp)
  have Bmid : B (7/8)=(B (3/4)+B 1)/2 := by
    dsimp [B,os]
    ring
  have bp : 0<B (7/8) := by rw [Bmid]; positivity
  have C : log (B (3/4))+log (B 1)≤2*log (B (7/8)) := by
    rw [←log_mul b4.ne' b1.ne',←show log ((B (7/8))^2)=2*log (B (7/8)) by rw [log_pow]; norm_num]
    apply log_le_log (mul_pos b4 b1)
    rw [Bmid]
    nlinarith only [sq_nonneg (B (3/4)-B 1)]
  change E P (f (3/4)) ≤ log (Z q (f (3/4))) + KL P q at h4
  change E P (f 1) ≤ log (Z q (f 1)) + KL P q at h1
  rw [h1'] at h1
  have A4 := hE (3/4) (by norm_num : (3/4:ℝ)≠0)
  have A1 := hE 1 one_ne_zero
  have A8 := hE (7/8) (by norm_num : (7/8:ℝ)≠0)
  have avg : t*((7/8)*P 1+P 2) =
      (t*((3/4)*P 1+P 2)+t*(1*P 1+P 2))/2 := by ring
  rw [avg,←A4,←A1,sharp] at A8
  change (7/8:ℝ)*log z ≤ log (B (7/8))
  linarith only [A8,h4,h1,h4',C]

end
end FranklHeldOrientationBinomialTiltEight
#print axioms FranklHeldOrientationBinomialTiltEight.actual_source_log_moment_eight

