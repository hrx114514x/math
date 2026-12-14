import Suite.FranklV22YZS12IndependentGate
import Suite.FranklV22YZS12GateUpper
import Suite.FranklV22ShiftActualMinorant
namespace FranklV22YZS12CalibratedGeometry
open Real Set FranklV22ShiftEntropyConcave FranklV22ShiftKernelJensen FranklV22ShiftActualMinorant

private theorem hn {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : 0≤h x := by
  rw [FranklV22ShiftLateScalar.h_eq_bin]
  exact binEntropy_nonneg hx.1 hx.2

private theorem hgeom {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    sqrt (h a)*sqrt (h b)≤h (sqrt (a*b)) := by
  have X := mul_self_sqrt ha.1
  have Y := mul_self_sqrt hb.1
  have A := lower_geometric (k:=0) (sqrt_nonneg a) (sqrt_nonneg b)
    ((sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ha.2⟩)) ((sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hb.2⟩))
    (by simpa [kfun,X] using hn ha) (by simpa [kfun,Y] using hn hb)
  rw [X,Y,←sqrt_mul ha.1] at A
  simpa [kfun] using A

private theorem hanti {u v : ℝ} (hu : (1/2:ℝ)≤u) (huv : u≤v) (hv : v≤1) : h v≤h u := by
  rw [FranklV22ShiftLateScalar.h_eq_bin]
  exact binEntropy_strictAntiOn.antitoneOn ⟨by simpa [one_div] using hu,huv.trans hv⟩
    ⟨by simpa [one_div] using hu.trans huv,hv⟩ huv

private theorem root_of_sq {a b : ℝ} (ha : 0≤a) (Q : a^2=b) : sqrt b=a := by
  rw [←Q,Real.sqrt_sq ha]

noncomputable def v0 (c r x : ℝ) := min (c*x) (r*(1-x))
noncomputable def b0 (c r x y : ℝ) := x*y+v0 c r x*v0 c r y

theorem geometric_calibrated_exact (t c r x y : ℝ)
    (ht : t∈Icc (1/2:ℝ) 1) (hc : c∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1)
    (htie : c*t=r*(1-t)) (hcal : t^2+(r*(1-t))^2=1/2)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    sqrt (h (b0 c r x x))*sqrt (h (b0 c r y y))≤h (b0 c r x y) := by
  have t01 : t∈Icc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)≤1/2).trans ht.1,ht.2⟩
  have lr (u : ℝ) (U : u≤t) : v0 c r u=c*u := by
    unfold v0
    apply min_eq_left
    nlinarith only [htie,mul_nonneg (sub_nonneg.mpr U) (add_nonneg hc.1 hr.1)]
  have ur (u : ℝ) (U : t≤u) : v0 c r u=r*(1-u) := by
    unfold v0
    apply min_eq_right
    nlinarith only [htie,mul_nonneg (sub_nonneg.mpr U) (add_nonneg hc.1 hr.1)]
  have d01 (u : ℝ) (H : u∈Icc (0:ℝ) 1) : b0 c r u u∈Icc (0:ℝ) 1 := by
    have V0 : 0≤v0 c r u := le_min (mul_nonneg hc.1 H.1) (mul_nonneg hr.1 (sub_nonneg.mpr H.2))
    have V1 : v0 c r u≤1-u := (min_le_right _ _).trans (mul_le_of_le_one_left (sub_nonneg.mpr H.2) hr.2)
    unfold b0
    refine ⟨add_nonneg (mul_nonneg H.1 H.1) (mul_nonneg V0 V0),?_⟩
    have Q := pow_le_pow_left₀ V0 V1 2
    nlinarith only [Q,mul_nonneg H.1 (sub_nonneg.mpr H.2)]
  have diagT : (1+c^2)*t^2=1/2 := by
    calc
      _ = t^2+(c*t)^2 := by ring
      _ = _ := by rw [htie,hcal]
  have hb0 (u v : ℝ) (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) : 0≤b0 c r u v := by
    unfold b0 v0
    exact add_nonneg (mul_nonneg hu.1 hv.1)
      (mul_nonneg (le_min (mul_nonneg hc.1 hu.1) (mul_nonneg hr.1 (sub_nonneg.mpr hu.2)))
        (le_min (mul_nonneg hc.1 hv.1) (mul_nonneg hr.1 (sub_nonneg.mpr hv.2))))
  have M (u v : ℝ) (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (huL : u≤t) (hvH : t≤v) :
      sqrt (h (b0 c r u u))*sqrt (h (b0 c r v v))≤h (b0 c r u v) := by
    let W := v+c*r*(1-v)
    let Y := W^2/(1+c^2)
    have cR : c*r≤1 := mul_le_one₀ hc.2 hr.1 hr.2
    have WT : (1+c^2)*t≤W := by
      have I : t+c*r*(1-t)=(1+c^2)*t := by
        linear_combination -c*htie
      unfold W
      nlinarith only [I,mul_nonneg (sub_nonneg.mpr hvH) (sub_nonneg.mpr cR)]
    have den : 0<1+c^2 := by positivity
    have YL : (1/2:ℝ)≤Y := by
      apply (le_div_iff₀ den).2
      have T := pow_le_pow_left₀ (mul_nonneg den.le t01.1) WT 2
      have Z : ((1+c^2)*t)^2=(1/2)*(1+c^2) := by
        calc
          _ = (1+c^2)*((1+c^2)*t^2) := by ring
          _ = _ := by rw [diagT]; ring
      rw [Z] at T
      exact T
    have YU : Y≤b0 c r v v := by
      apply (div_le_iff₀ den).2
      unfold W b0
      rw [ur v hvH]
      nlinarith only [sq_nonneg (c*v-r*(1-v))]
    have GG : sqrt (b0 c r u u*Y)=b0 c r u v := by
      apply root_of_sq (hb0 u v hu hv)
      unfold Y W b0
      rw [lr u huL,ur v hvH]
      field_simp [den.ne']
      ring
    have H₁ := hgeom (d01 u hu) (show Y∈Icc 0 1 from ⟨YL.trans' (by norm_num),YU.trans (d01 v hv).2⟩)
    rw [GG] at H₁
    have H₂ := hanti YL YU (d01 v hv).2
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt H₂) (sqrt_nonneg _)).trans H₁
  by_cases X : x≤t <;> by_cases Y : y≤t
  · have R : sqrt (b0 c r x x*b0 c r y y)=b0 c r x y := by
      apply root_of_sq (hb0 x y hx hy)
      unfold b0
      rw [lr x X,lr y Y]
      ring
    exact (hgeom (d01 x hx) (d01 y hy)).trans_eq (congrArg h R)
  · exact M x y hx hy X (le_of_not_ge Y)
  · have H := M y x hy hx Y (le_of_not_ge X)
    have T : b0 c r y x=b0 c r x y := by unfold b0; ring
    simpa only [T,mul_comm (sqrt (h (b0 c r y y))) (sqrt (h (b0 c r x x)))] using H
  · have xT := le_of_not_ge X
    have yT := le_of_not_ge Y
    have HH : (1/2:ℝ)≤b0 c r x y := by
      have rx2 := pow_le_pow_left₀ hr.1 hr.2 2
      have k1 : 0≤y-r^2*(1-y) := by
        have A := mul_le_mul_of_nonneg_right rx2 (sub_nonneg.mpr hy.2)
        linarith only [A,yT,ht.1]
      have k2 : 0≤t-r^2*(1-t) := by
        have A := mul_le_mul_of_nonneg_right rx2 (sub_nonneg.mpr ht.2)
        linarith only [A,ht.1]
      unfold b0
      rw [ur x xT,ur y yT]
      nlinarith only [hcal,mul_nonneg (sub_nonneg.mpr xT) k1,mul_nonneg (sub_nonneg.mpr yT) k2]
    have CS : b0 c r x y≤sqrt (b0 c r x x*b0 c r y y) := by
      apply le_sqrt_of_sq_le
      unfold b0
      nlinarith only [sq_nonneg (x*v0 c r y-y*v0 c r x)]
    have U : sqrt (b0 c r x x*b0 c r y y)≤1 :=
      sqrt_le_iff.mpr ⟨zero_le_one,by simpa using mul_le_one₀ (d01 x hx).2 (d01 y hy).1 (d01 y hy).2⟩
    exact (hgeom (d01 x hx) (d01 y hy)).trans (hanti HH CS U)
#print axioms geometric_calibrated_exact

open FranklV22YZS12GateOptimizer
noncomputable def gateShift (d : Choice) (x : ℝ) : ℝ :=
  match d with
  | none => 0
  | some t => displacement t.1 x
noncomputable def sourcePair (d : Choice) (x y : ℝ) := x*y+gateShift d x*gateShift d y

theorem actual_calibrated_geometric (d : Choice) (x y : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    gateFeature d x*gateFeature d y≤h (sourcePair d x y) := by
  cases d with
  | none =>
    have R : sqrt (x^2*y^2)=x*y :=
      root_of_sq (mul_nonneg hx.1 hy.1) (by ring)
    refine ?_
    simpa [gateFeature,FranklV22YZBreakpoints.g,sourcePair,gateShift,R] using
      hgeom (show x^2∈Icc (0:ℝ) 1 by
        rw [pow_two]; exact ⟨mul_nonneg hx.1 hx.1,mul_le_one₀ hx.2 hx.1 hx.2⟩)
        (show y^2∈Icc (0:ℝ) 1 by
          rw [pow_two]; exact ⟨mul_nonneg hy.1 hy.1,mul_le_one₀ hy.2 hy.1 hy.2⟩)
  | some t =>
    have R0 : 0<sqrt (2:ℝ) := sqrt_pos.2 (by norm_num)
    have R1 : 1<sqrt (2:ℝ) := by
      by_contra! H
      have T := pow_le_pow_left₀ R0.le H 2
      norm_num at T
    have t0 : 0<t.1 := (by norm_num : (0:ℝ)<1/2).trans_le t.2.1
    have t1 : t.1<1 := t.2.2.trans_lt ((div_lt_iff₀ R0).2 (by linarith only [R1]))
    let θ := (1/2-t.1^2)/(1-t.1)^2
    let r := sqrt θ
    let c := r*(1-t.1)/t.1
    have T0 := (le_div_iff₀ R0).1 t.2.2
    have T1 := pow_le_pow_left₀ (mul_nonneg t0.le R0.le) T0 2
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤2),one_pow] at T1
    have θ0 : 0≤θ := div_nonneg (by linarith only [T1]) (sq_nonneg _)
    have θ1 : θ≤1 := by
      apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr t1))).2
      nlinarith only [sq_nonneg (t.1-1/2)]
    have rI : r∈Icc (0:ℝ) 1 := ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨zero_le_one,by simpa using θ1⟩⟩
    have cI : c∈Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (mul_nonneg rI.1 (sub_nonneg.mpr t1.le)) t0.le,?_⟩
      apply (div_le_iff₀ t0).2
      have W := mul_le_of_le_one_left (sub_nonneg.mpr t1.le) rI.2
      linarith only [W,t.2.1]
    have eq : c*t.1=r*(1-t.1) := div_mul_cancel₀ _ t0.ne'
    have hcal : t.1^2+(r*(1-t.1))^2=1/2 := by
      rw [mul_pow,show r^2=θ from sq_sqrt θ0]
      unfold θ
      rw [div_mul_cancel₀ _ (sq_pos_of_pos (sub_pos.mpr t1)).ne']
      ring
    have C := geometric_calibrated_exact t.1 c r x y ⟨t.2.1,t1.le⟩ cI rI eq hcal hx hy
    simpa only [gateFeature,sourcePair,gateShift,b0,v0,c,r,θ,displacement,pow_two] using C
#print axioms actual_calibrated_geometric

open FranklV22YZS12GateUpper FranklV22YZS12IndependentGate
theorem gateShift_three_bounds (d : Choice) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 
    0≤gateShift d x ∧ gateShift d x≤x ∧ gateShift d x≤1-x := by
  cases d with
  | none => exact ⟨le_rfl,hx.1,sub_nonneg.mpr hx.2⟩
  | some t =>
    have D := displacement_bounds t.1 x t.2 hx
    exact ⟨D.1,displacement_le_omission t.1 x t.2 hx,D.2⟩
theorem sourcePair_range (d : Choice) (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    x*y≤sourcePair d x y ∧ sourcePair d x y≤y := by
  have X := gateShift_three_bounds d x hx
  have Y := gateShift_three_bounds d y hy
  unfold sourcePair
  exact ⟨le_add_of_nonneg_right (mul_nonneg X.1 Y.1),
    by nlinarith only [mul_le_mul X.2.2 Y.2.1 Y.1 (sub_nonneg.mpr hx.2)]⟩

theorem actual_calibrated_cross (d : Choice) (x y : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) : x*h y≤h (sourcePair d x y) := by
  have B := sourcePair_range d x y hx hy
  rcases eq_or_lt_of_le hy.1 with E|Y
  · subst y
    have B0 : sourcePair d x 0=0 := by rw [mul_zero] at B; exact le_antisymm B.2 B.1
    rw [B0]
    simp [h]
  · let z := sourcePair d x y/y
    have L : x≤z := (le_div_iff₀ Y).2 B.1
    have R : z≤1 := (div_le_one Y).2 B.2
    have C := (K_concave (0:ℝ)).2 hy (show (0:ℝ)∈Set.Icc 0 1 from ⟨by norm_num,by norm_num⟩)
      (hx.1.trans L) (sub_nonneg.mpr R) (show z+(1-z)=1 by ring)
    have M : z*y=sourcePair d x y := div_mul_cancel₀ _ Y.ne'
    have D : z*h y≤h (sourcePair d x y) := by
      simpa [kfun,h,M] using C
    exact (mul_le_mul_of_nonneg_right L (hn hy)).trans D

theorem actual_calibrated_gate_threshold {I : Type*} [Fintype I] (d : Choice)
    (w x : I→ℝ) (t : ℝ) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    thresholdScore w x (fun i=>gateFeature d (x i)) t≤∑ i,∑ j,w i*w j*h (sourcePair d (x i) (x j)) := by
  have H := threshold_entropy_from_actual_kernel w x (fun i=>gateFeature d (x i)) (fun i=>h (x i))
    (fun i j=>h (sourcePair d (x i) (x j))) t hw hW hx (fun i=>gateFeature_two_entropy d (x i) (hx i)) ?_
  · unfold thresholdScore
    simp_rw [Finset.sum_filter]
    have E₁ : (∑ i, if t≤x i then w i*gateFeature d (x i) else 0) =
        ∑ i,w i*(if t≤x i then gateFeature d (x i) else 0) := by simp_rw [mul_ite,mul_zero]
    have E₂ : (∑ i, if x i<t then w i*gateFeature d (x i) else 0) =
        ∑ i,w i*(if t≤x i then 0 else gateFeature d (x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases H : t≤x i <;> simp [H,not_lt.mpr,lt_of_not_ge]
    have E₃ : (∑ i, if t≤x i then w i*x i else 0) = ∑ i,w i*(if t≤x i then x i else 0) := by
      simp_rw [mul_ite,mul_zero]
    rwa [E₁,E₂,E₃]
  · intro i j
    by_cases X : t≤x i <;> by_cases Y : t≤x j
    · simpa [X,Y] using actual_calibrated_geometric d (x i) (x j) (hx i) (hx j)
    · simpa [X,Y] using actual_calibrated_cross d (x i) (x j) (hx i) (hx j)
    · have Q : sourcePair d (x i) (x j)=sourcePair d (x j) (x i) := by unfold sourcePair; ring
      simpa [X,Y,Q,mul_comm (x j) (h (x i))] using actual_calibrated_cross d (x j) (x i) (hx j) (hx i)
    · simpa [X,Y] using actual_calibrated_geometric d (x i) (x j) (hx i) (hx j)
#print axioms actual_calibrated_gate_threshold

open Finset FranklV22YZEndpointBB FranklV22YZEndpointSharpActual FranklV22YZEndpointGibbs
noncomputable def fairTable (d : Choice) (x y : ℝ) (i : AB) :=
  (Q (x+gateShift d x) (y+gateShift d y) i+
   Q (x-gateShift d x) (y-gateShift d y) i)/2

theorem fair_realized_gate_table (d : Choice) (x y : ℝ)
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    (∀ i,0≤fairTable d x y i) ∧ (∑ i,fairTable d x y i=1) ∧
    push F (fairTable d x y)=om x ∧ push S (fairTable d x y)=om y ∧
    push U (fairTable d x y)=om (sourcePair d x y) := by
  have XT := gateShift_three_bounds d x hx
  have YT := gateShift_three_bounds d y hy
  have A : x+gateShift d x∈Set.Icc (0:ℝ) 1 := ⟨by linarith only [hx.1,XT.1],by linarith only [XT.2.2]⟩
  have B : y+gateShift d y∈Set.Icc (0:ℝ) 1 := ⟨by linarith only [hy.1,YT.1],by linarith only [YT.2.2]⟩
  have C : x-gateShift d x∈Set.Icc (0:ℝ) 1 := ⟨by linarith only [XT.2.1],by linarith only [hx.2,XT.1]⟩
  have D : y-gateShift d y∈Set.Icc (0:ℝ) 1 := ⟨by linarith only [YT.2.1],by linarith only [hy.2,YT.1]⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    exact div_nonneg (add_nonneg (Q_nonneg _ _ A B i) (Q_nonneg _ _ C D i)) (by norm_num)
  · unfold fairTable
    rw [←sum_div,sum_add_distrib,Q_total,Q_total]
    norm_num
  · funext i
    cases i <;> simp [push,F,om,fairTable,Q,q,Fintype.sum_prod_type,Fintype.sum_bool,sum_filter] <;> ring
  · funext i
    cases i <;> simp [push,S,om,fairTable,Q,q,Fintype.sum_prod_type,Fintype.sum_bool,sum_filter] <;> ring
  · funext i
    cases i <;> simp [push,U,om,fairTable,sourcePair,Q,q,Fintype.sum_prod_type,Fintype.sum_bool,sum_filter] <;> ring
#print axioms fair_realized_gate_table
end FranklV22YZS12CalibratedGeometry
