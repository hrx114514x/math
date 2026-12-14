import Suite.PrattResumeEarlyBoundedProgressionRow
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Pratt
open Set MeasureTheory Classical
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 6500000

/-- Exact Riemann interval correction for the actual finite AP Abel
model. This bounds both sides without approximating individual primes.
The mesh error telescopes in the actual antitone test. -/
theorem pratt_seed_AP_model_continuum (p a n : ℕ) (w : ℝ→ℝ)
    (hp : 0<p) (ha : 1≤Real.log (a:ℝ)) (haN : 1<a)
    (hC : ContinuousOn w (Icc (a:ℝ) ((a+n:ℕ):ℝ)))
    (hA : AntitoneOn w (Icc (a:ℝ) ((a+n:ℕ):ℝ))) :
    let d := fun x : ℝ=>(1-(Real.log x)⁻¹)/((p:ℝ)*Real.log x)
    let I := prattEarlyAbelModel (prattEarlyCountModel p) (fun j=>w (j:ℝ)) a n
    I≤∫ x : ℝ in (a:ℝ)..((a+n:ℕ):ℝ),w x*d x ∧
    (∫ x : ℝ in (a:ℝ)..((a+n:ℕ):ℝ),w x*d x) ≤
      I+(w (a:ℝ)-w ((a+n:ℕ):ℝ))/((p:ℝ)*Real.log (a:ℝ)) := by
  dsimp only
  let d := fun x : ℝ=>(1-(Real.log x)⁻¹)/((p:ℝ)*Real.log x)
  let M := fun x : ℝ=>x/((p:ℝ)*Real.log x)
  let U := ((a+n:ℕ):ℝ)
  let C := 1/((p:ℝ)*Real.log (a:ℝ))
  let I := prattEarlyAbelModel (prattEarlyCountModel p) (fun j=>w (j:ℝ)) a n
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have ha1 : (1:ℝ)<a := by exact_mod_cast haN
  have ha0 : (0:ℝ)<a := zero_lt_one.trans ha1
  have hL0 : 0<Real.log (a:ℝ) := Real.log_pos ha1
  have hC0 : 0<C := by dsimp [C]; positivity
  have hd (x : ℝ) (hx : (a:ℝ)≤x) : 0≤d x ∧ d x≤C := by
    have hlog := Real.log_le_log ha0 hx
    have hL : 1≤Real.log x := ha.trans hlog
    have hL' : 0<Real.log x := hL0.trans_le hlog
    have hInv : (Real.log x)⁻¹≤1 := inv_le_one_of_one_le₀ hL
    have hP1 : 0≤(Real.log x)⁻¹ := inv_nonneg.mpr hL'.le
    refine ⟨div_nonneg (by linarith only [hInv]) (by positivity),?_⟩
    apply (div_le_div_of_nonneg_right (show 1-(Real.log x)⁻¹≤1 by linarith only [hP1])
      (show 0≤(p:ℝ)*Real.log x by positivity)).trans
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog hp0.le)
  have hDeriv (x : ℝ) (hx : (a:ℝ)≤x) : HasDerivAt M (d x) x := by
    have hx1 := ha1.trans_le hx
    have hx0 := zero_lt_one.trans hx1
    have hl := Real.log_pos hx1
    have H := (hasDerivAt_id x).div ((Real.hasDerivAt_log hx0.ne').const_mul (p:ℝ))
      (by positivity : (p:ℝ)*Real.log x≠0)
    convert H using 1
    dsimp [d]
    field_simp [hp0.ne',hx0.ne',hl.ne']
    ring
  have hdC : ContinuousOn d (Icc (a:ℝ) U) := by
    have HLog : ContinuousOn (fun x : ℝ=>Real.log x) (Icc (a:ℝ) U) :=
      continuousOn_id.log (fun x hx=>(ha0.trans_le hx.1).ne')
    have HH (x : ℝ) (hx : x∈Icc (a:ℝ) U) : Real.log x≠0 := (Real.log_pos (ha1.trans_le hx.1)).ne'
    exact (continuousOn_const.sub (HLog.inv₀ HH)).div (continuousOn_const.mul HLog)
      (fun x hx=>mul_ne_zero hp0.ne' (HH x hx))
  have hDInt (x y : ℝ) (hx : (a:ℝ)≤x) (hy : y≤U) (hxy : x≤y) :
      IntervalIntegrable d volume x y :=
    (hdC.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)).intervalIntegrable
  have hWInt (x y : ℝ) (hx : (a:ℝ)≤x) (hy : y≤U) (hxy : x≤y) :
      IntervalIntegrable (fun z=>w z*d z) volume x y :=
    ((hC.mul hdC).mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)).intervalIntegrable
  have hCell (i : ℕ) (hi : i<n) :
      (M ((a:ℝ)+(i:ℝ)+1)-M ((a:ℝ)+(i:ℝ)))*w ((a:ℝ)+(i:ℝ)+1) ≤
        (∫ x in ((a:ℝ)+(i:ℝ))..((a:ℝ)+(i:ℝ)+1), w x*d x) ∧
      (∫ x in ((a:ℝ)+(i:ℝ))..((a:ℝ)+(i:ℝ)+1), w x*d x) ≤
        (M ((a:ℝ)+(i:ℝ)+1)-M ((a:ℝ)+(i:ℝ)))*w ((a:ℝ)+(i:ℝ)+1)+
          C*(w ((a:ℝ)+(i:ℝ))-w ((a:ℝ)+(i:ℝ)+1)) := by
    let x := (a:ℝ)+(i:ℝ)
    let y := x+1
    have hx : (a:ℝ)≤x := by dsimp [x]; linarith [show 0≤(i:ℝ) by positivity]
    have hy : y≤U := by
      have hI : (i:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt hi)
      dsimp [x,y,U]
      push_cast
      linarith only [hI]
    have hxy : x≤y := by dsimp [y]; linarith
    have hdS := hDInt x y hx hy hxy
    have hwS := hWInt x y hx hy hxy
    have hDiff : (∫ t in x..y,d t)=M y-M x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>hDeriv t
        (hx.trans ((uIcc_of_le hxy ▸ ht).1))) hdS
    have hDiff2 : (∫ t in x..y,w y*d t)=(M y-M x)*w y := by
      rw [intervalIntegral.integral_const_mul,hDiff,mul_comm]
    constructor
    · change _ ≤ (∫ t in x..y,w t*d t)
      rw [←hDiff2]
      exact intervalIntegral.integral_mono_on (μ:=volume) hxy
        (hdS.const_mul _) hwS (fun t ht=>
          mul_le_mul_of_nonneg_right
          (hA ⟨hx.trans ht.1,ht.2.trans hy⟩ ⟨hx.trans hxy,hy⟩ ht.2)
          (hd t (hx.trans ht.1)).1)
    · change (∫ t in x..y,w t*d t)≤(M y-M x)*w y+C*(w x-w y)
      have H := intervalIntegral.integral_mono_on (μ:=volume) hxy hwS
        ((hdS.const_mul (w y)).add intervalIntegrable_const)
        (f:=fun t=>w t*d t) (g:=fun t=>w y*d t+C*(w x-w y)) (by
          intro t ht
          have htS : t∈Icc (a:ℝ) U := ⟨hx.trans ht.1,ht.2.trans hy⟩
          have H₁ := hA ⟨hx,hxy.trans hy⟩ htS ht.1
          have H₂ := hA htS ⟨hx.trans hxy,hy⟩ ht.2
          have H₃ := mul_le_mul (show w t-w y≤w x-w y by linarith only [H₁])
            (hd t htS.1).2 (hd t htS.1).1 (by linarith only [H₁,H₂])
          change w t*d t≤w y*d t+C*(w x-w y)
          nlinarith only [H₃])
      rw [intervalIntegral.integral_add (hdS.const_mul _) intervalIntegrable_const,hDiff2,
        intervalIntegral.integral_const,smul_eq_mul] at H
      simpa only [show y-x=1 by dsimp [y]; ring,one_mul] using H
  have hSum (m : ℕ) (hm : m≤n) :
    (∑ i∈Finset.range m, ∫ x : ℝ in ((a:ℝ)+(i:ℝ))..((a:ℝ)+(i:ℝ)+1),w x*d x) =
      ∫ x : ℝ in (a:ℝ)..((a:ℝ)+(m:ℝ)),w x*d x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih (by omega),Nat.cast_succ]
      have hAux : (a:ℝ)+(m:ℝ)+1=(a:ℝ)+((m:ℝ)+1) := by ring
      rw [←hAux]
      have h0 : (a:ℝ)≤(a:ℝ)+(m:ℝ) := by linarith [show 0≤(m:ℝ) by positivity]
      have hi : (m:ℝ)+1≤n := by exact_mod_cast hm
      have hU₁ : (a:ℝ)+(m:ℝ)+1≤U := by dsimp [U]; push_cast; linarith only [hi]
      have hU₀ : (a:ℝ)+(m:ℝ)≤U := by linarith only [hU₁]
      exact intervalIntegral.integral_add_adjacent_intervals (hWInt _ _ le_rfl hU₀ h0)
        (hWInt _ _ h0 hU₁ (by linarith))
  have hI : I = ∑ i∈Finset.range n,
      (M ((a:ℝ)+(i:ℝ)+1)-M ((a:ℝ)+(i:ℝ)))*w ((a:ℝ)+(i:ℝ)+1) := by
    unfold I prattEarlyAbelModel
    rw [←pratt_early_discrete_abel (prattEarlyCountModel p) (fun j : ℕ=>w (j:ℝ)) a n]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [prattEarlyCountModel,M,Nat.cast_add,Nat.cast_one]
  change I≤_ ∧ _≤I+_
  rw [hI,←show (∑ i∈Finset.range n, ∫ x : ℝ in ((a:ℝ)+(i:ℝ))..((a:ℝ)+(i:ℝ)+1),w x*d x)=
      ∫ x : ℝ in (a:ℝ)..U,w x*d x by simpa only [U,Nat.cast_add] using hSum n le_rfl]
  constructor
  · exact Finset.sum_le_sum (fun i hi=>(hCell i (Finset.mem_range.mp hi)).1)
  · have H := Finset.sum_le_sum (fun i hi=>(hCell i (Finset.mem_range.mp hi)).2)
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at H
    apply H.trans_eq
    congr 1
    have E : (∑ i∈Finset.range n,(w ((a:ℝ)+(i:ℝ))-w ((a:ℝ)+(i:ℝ)+1)))=
      w (a:ℝ)-w ((a+n:ℕ):ℝ) := by
      have T := pratt_early_sum_step_telescope (fun j=>w (j:ℝ)) a n
      push_cast at T
      calc
        _ = -(∑ i∈Finset.range n,(w ((a:ℝ)+(i:ℝ)+1)-w ((a:ℝ)+(i:ℝ)))) := by
          rw [←Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [T,Nat.cast_add]; ring
    rw [E]
    dsimp [C]
    ring

#print axioms pratt_seed_AP_model_continuum
end
end Pratt

