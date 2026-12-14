import Suite.FranklS31CenteredBoxInterp
import Suite.FranklS31CenteredRectangle
import Suite.FranklS31OriginalDebitDifference
import Suite.FranklS31AllOriginalRankDebits

namespace FranklS31CenteredBox
open FranklS31Directed FranklS31CenteredDerivative FranklS31CenteredRectangle
open FranklS31OriginalDebitDifference
open FranklS31TightRowOne (E C sq a0 m z energy M k hdelta shiftD tau eta feat stress fixed
  sub_real mul_real A0_real)
open FranklV22YZEarlyTangent (A0 A0_derivative)
open Set Real

private def ρ₀ : ℕ→ℝ := fun _=>0
private noncomputable def qR : ℝ := 0.8556
private noncomputable def xL : ℝ := ((x₀-radius:ℚ):ℝ)
private noncomputable def xH : ℝ := ((x₀+radius:ℚ):ℝ)
private noncomputable def yL : ℝ := ((y₀-radius:ℚ):ℝ)
private noncomputable def yH : ℝ := ((y₀+radius:ℚ):ℝ)

private theorem region_env {x y : ℝ} (hx : x∈Set.Icc xL xH) (hy : y∈Set.Icc yL yH) :
    ∀ i,(region i).Holds (PEnv x y i) := by
  intro i
  rcases i with _|i
  · norm_num [region,Box.point,Box.Holds,PEnv]
  rcases i with _|i
  · exact hx
  rcases i with _|i
  · exact hy
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem center_env :
    ∀ i,(center i).Holds (PEnv (x₀:ℝ) (y₀:ℝ) i) := by
  intro i
  rcases i with _|i
  · norm_num [center,Box.point,Box.Holds,PEnv]
  rcases i with _|i
  · exact holds_point _
  rcases i with _|i
  · exact holds_point _
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem abs_le_box {u l h : ℝ} (hu : u∈Set.Icc l h) :
    |u|≤max |l| |h| := by
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (neg_le_neg (le_max_left |l| |h|)).trans ((neg_abs_le l).trans hu.1)
  · exact hu.2.trans ((le_abs_self h).trans (le_max_right |l| |h|))

private theorem siteX_diff {u : ℝ} (hp : u∈Set.Ioo (0:ℝ) 1)
    (hd : siteD (k.real ρ₀) u≠0)
    (hg : 0<extraGain (k.real ρ₀) (hdelta.real ρ₀) (shiftD.real ρ₀) u) :
    HasDerivAt (realSite true) (siteDerivative true u) u := by
  have H := site_derivative (M.real ρ₀) (energy.real ρ₀) (eta.real ρ₀) (m.real ρ₀)
    (commonFreeHinge (k.real ρ₀) (tau.real ρ₀) (m.real ρ₀) (hdelta.real ρ₀) (shiftD.real ρ₀)) hp
    (commonFreeHinge_inactive_derivative (k.real ρ₀) (tau.real ρ₀) (m.real ρ₀)
      (hdelta.real ρ₀) (shiftD.real ρ₀) hp hd hg)
  exact H

private theorem siteY_diff {v : ℝ} (hp : v∈Set.Ioo (0:ℝ) 1) :
    HasDerivAt (realSite false) (siteDerivative false v) v := by
  exact site_derivative (M.real ρ₀) (energy.real ρ₀) (eta.real ρ₀) (m.real ρ₀)
    (commonConstrained (k.real ρ₀) (tau.real ρ₀) (m.real ρ₀)) hp
    (commonConstrained_derivative (k.real ρ₀) (tau.real ρ₀) (m.real ρ₀) hp)

private theorem derivative_guards {u v : ℝ} (hu : u∈Set.Icc xL xH) (hv : v∈Set.Icc yL yH) :
    u∈Set.Ioo (0:ℝ) 1 ∧ v∈Set.Ioo (0:ℝ) 1 ∧ A0 u≠A0 v := by
  have anti : StrictAntiOn A0 (Set.Ioo (0:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun x hx=>(A0_derivative x hx).continuousAt.continuousWithinAt
    · intro x hx
      have H := interior_subset hx
      rw [(A0_derivative x H).deriv]
      exact div_neg_of_neg_of_pos (log_neg (sub_pos.mpr H.2) (by linarith only [H.1])) (pow_pos H.1 _)
  have uI : u∈Set.Ioo (0:ℝ) 1 := ⟨(by norm_num [xL,x₀,radius] : (0:ℝ)<xL).trans_le hu.1,
    hu.2.trans_lt (by norm_num [xH,x₀,radius])⟩
  have vI : v∈Set.Ioo (0:ℝ) 1 := ⟨(by norm_num [yL,y₀,radius] : (0:ℝ)<yL).trans_le hv.1,
    hv.2.trans_lt (by norm_num [yH,y₀,radius])⟩
  exact ⟨uI,vI,ne_of_gt (anti uI vI (hu.2.trans_lt ((by norm_num [xH,yL,x₀,y₀,radius] : xH<yL).trans_le hv.1)))⟩

/-- Uses only the actual center, two partial enclosures and branch guards.
No caller derivative or direct lower bound assumption beyond that
specific Boolean rectangle certificate. -/
theorem centered_box_floor_conditional {x y : ℝ}
    (hx : x∈Set.Icc ((x₀-radius:ℚ):ℝ) ((x₀+radius:ℚ):ℝ))
    (hy : y∈Set.Icc ((y₀-radius:ℚ):ℝ) ((y₀+radius:ℚ):ℝ))
    (ok : centered_check=true) :
    (0.0065:ℝ)≤score 0.8556 x y := by
  let mid := stress.intervalFast center
  let dx := DX.intervalFast region
  let dy := DY.intervalFast region
  let gh := hingeSafe.intervalFast region
  let rp := rootPositive.intervalFast region
  have tests := ok
  simp only [centered_check,Bool.and_eq_true,decide_eq_true_eq] at tests
  rcases tests with ⟨⟨⟨⟨⟨⟨⟨hmid,hxok⟩,hyok⟩,hgh⟩,hrp⟩,hlo⟩,hhi⟩,
    ghpos,rppos,hlopos,hhipos,allbound⟩
  have absB (u v : ℝ) (hu : u∈Set.Icc xL xH) (hv : v∈Set.Icc yL yH) :
      HasDerivAt (fun p=>score 0.8556 p v) (DX.real (PEnv u v)) u ∧
      HasDerivAt (score 0.8556 u) (DY.real (PEnv u v)) v := by
    obtain ⟨uI,vI,hD⟩ := derivative_guards hu hv
    have RG := region_env hu hv
    have G := intervalFast_sound hingeSafe _ _ RG hgh
    have P := intervalFast_sound rootPositive _ _ RG hrp
    have GP : 0<hingeSafe.real (PEnv u v) :=
      (by exact_mod_cast ghpos : (0:ℝ)<(gh.2.lo:ℝ)).trans_le G.1
    have PP : 0<rootPositive.real (PEnv u v) :=
      (by exact_mod_cast rppos : (0:ℝ)<(rp.2.lo:ℝ)).trans_le P.1
    simp only [rootPositive,sub_real,A0_real,FranklS31TightRowOne.sq,mul_real,Expr.real,PEnv] at PP
    simp only [hingeSafe,sub_real,mul_real,sqrtE,A0_real,FranklS31TightRowOne.sq,Expr.real,PEnv] at GP
    have PP' : 0<siteD (k.real ρ₀) u := PP
    have GP' : 0<extraGain (k.real ρ₀) (hdelta.real ρ₀) (shiftD.real ρ₀) u := GP
    have hN : siteD (k.real ρ₀) u≠0 := ne_of_gt PP'
    have hs := siteX_diff uI hN GP'
    have ht := siteY_diff vI
    have X := pair_x_derivative ((fixed (C 0.8556)).real ρ₀) (A0 0.8556) 0.015095317 0.0099923 0.1035
      (realSite true) (realSite false) (siteDerivative true) uI vI hD hs
    have Y := pair_y_derivative ((fixed (C 0.8556)).real ρ₀) (A0 0.8556) 0.015095317 0.0099923 0.1035
      (realSite true) (realSite false) (siteDerivative false) uI vI hD ht
    constructor
    · rw [DX,partial_eval]
      exact X.const_mul _
    · rw [DY,partial_eval]
      exact Y.const_mul _
  have xC : (x₀:ℝ)∈Set.Icc xL xH := by norm_num [xL,xH,x₀,radius,Set.mem_Icc]
  have yC : (y₀:ℝ)∈Set.Icc yL yH := by norm_num [yL,yH,y₀,radius,Set.mem_Icc]
  obtain ⟨u,hu,v,hv,he⟩ := centered_rectangle_identity (score 0.8556)
    (fun u v=>DX.real (PEnv u v)) (fun u v=>DY.real (PEnv u v)) hx hy xC yC
    (fun u hu v hv=>(absB u v hu hv).1) (fun u hu v hv=>(absB u v hu hv).2)
  have XX := intervalFast_sound DX _ _ (region_env hu hy) hxok
  have YY := intervalFast_sound DY _ _ (region_env xC hv) hyok
  have MM := intervalFast_sound stress _ _ center_env hmid
  rw [score_eval] at MM
  have XP : |DX.real (PEnv u y)|≤((max |dx.2.lo| |dx.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box XX
  have YP : |DY.real (PEnv x₀ v)|≤((max |dy.2.lo| |dy.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box YY
  have xd : |x-(x₀:ℝ)|≤(radius:ℝ) := by
    push_cast at hx
    exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have yd : |y-(y₀:ℝ)|≤(radius:ℝ) := by
    push_cast at hy
    exact abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have bound (v t B : ℝ) (hv : |v|≤B) (ht : |t|≤(radius:ℝ)) :
      -((radius:ℝ)*B)≤v*t := by
    have h := mul_le_mul hv ht (abs_nonneg _) ((abs_nonneg v).trans hv)
    rw [←abs_mul,mul_comm B] at h
    exact (neg_le_neg h).trans (neg_abs_le _)
  have HH := (Rat.cast_le (K:=ℝ)).2 allbound
  push_cast at HH
  have bx := bound _ _ _ XP xd
  have by' := bound _ _ _ YP yd
  simp only [Rat.cast_max,Rat.cast_abs] at bx by'
  norm_num at HH
  rw [show (0.0065:ℝ)=13/2000 by norm_num]
  linarith only [he,HH,bx,by',MM.1]

theorem centered_box_exact_net {x y : ℝ}
    (hx : x∈Set.Icc ((x₀-radius:ℚ):ℝ) ((x₀+radius:ℚ):ℝ))
    (hy : y∈Set.Icc ((y₀-radius:ℚ):ℝ) ((y₀+radius:ℚ):ℝ)) :
    -(0.0018:ℝ)≤score 0.8556 x y-exactDebit 0.1329314 := by
  have H := centered_box_floor_conditional hx hy centered_box_checked
  have D := exact_seven_debit_upper (0:Fin 7)
  have K : (FranklS31AllOriginalRankDebits.originalSeven (0:Fin 7)).κ=(0.1329314:ℚ) := by decide +kernel
  have U : (FranklS31AllOriginalRankDebits.originalSeven (0:Fin 7)).upperDebit=(0.0083:ℚ) := by decide +kernel
  rw [K,U] at D
  norm_num at D ⊢
  linarith only [H,D]

end FranklS31CenteredBox
#print axioms FranklS31CenteredBox.centered_box_floor_conditional
#print axioms FranklS31CenteredBox.centered_box_exact_net
