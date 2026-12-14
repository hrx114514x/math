import Suite.FranklV22YZPlaneIntervals
import Suite.FranklV22ShiftRatEntropy
namespace FranklV22YZEndpointCompact
open Real Set FranklV22ShiftEntropyConcave
open FranklV22ShiftRatEntropy FranklV22ShiftRatLog
def costQ (p : ℚ) : ℚ := p^2+3*(1-p)^2
def cert (a b c d W : ℚ) : Bool :=
  decide (1/2≤a ∧ b≤1 ∧ 1/2≤c ∧ d≤1 ∧ 0≤W ∧ W≤1 ∧ valid b ∧ valid d ∧
  0<costQ (a*c) ∧ 1≤normalized (costQ (a*c)) ∧
    upper (costQ (a*c))≤(1-W)*((1-d)*Hlo b+(1-b)*Hlo d))
def check : Nat→ℚ→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,a,b,c,d,W => decide (1/2≤a ∧ 1/2≤c ∧ 1/2≤a*c) || cert a b c d W
  | n+1,a,b,c,d,W =>
    if decide (1/2≤a ∧ 1/2≤c ∧ 1/2≤a*c) || cert a b c d W then true
    else if d-c≤b-a then
      check n a ((a+b)/2) c d W && check n ((a+b)/2) b c d W
    else check n a b c ((c+d)/2) W && check n a b ((c+d)/2) d W
noncomputable def V (x y : ℝ) := (1-y)*h x+(1-x)*h y
theorem cert_sound (a b c d W : ℚ) (C : cert a b c d W=true)
    (x y : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hp : x*y<1/2) :
    log ((x*y)^2+3*(1-x*y)^2) ≤ (1-(W:ℝ))*V x y := by
  obtain ⟨ha,hb,hc,hd,hW,hW1,hB,hD,P,N,S⟩ := of_decide_eq_true C
  have A : 1/2≤(a:ℝ) := by have T := (Rat.cast_le (K:=ℝ)).2 ha; push_cast at T; exact T
  have B : (b:ℝ)≤1 := by exact_mod_cast hb
  have E : 1/2≤(c:ℝ) := by have T := (Rat.cast_le (K:=ℝ)).2 hc; push_cast at T; exact T
  have D : (d:ℝ)≤1 := by exact_mod_cast hd
  have wx : 0≤1-(W:ℝ) := sub_nonneg.mpr (by exact_mod_cast hW1)
  have x0 : 0≤x := by linarith [hx.1]
  have y0 : 0≤y := by linarith [hy.1]
  have ac : (a:ℝ)*(c:ℝ)≤x*y := mul_le_mul hx.1 hy.1 (by linarith) x0
  have haC : 0≤(a:ℝ)*(c:ℝ) := mul_nonneg (by linarith) (by linarith)
  have DK := mul_nonneg (sub_nonneg.mpr ac) (show 0≤6-4*(x*y+(a:ℝ)*(c:ℝ)) by linarith)
  have K : (x*y)^2+3*(1-x*y)^2≤((a:ℝ)*(c:ℝ))^2+3*(1-(a:ℝ)*(c:ℝ))^2 := by nlinarith only [DK]
  have Hlog := (directed_log (costQ (a*c)) P N).2
  simp [costQ] at Hlog
  push_cast at Hlog
  have HR := Real.strictMonoOn_log.monotoneOn
    (show (x*y)^2+3*(1-x*y)^2∈Ioi (0:ℝ) by apply Set.mem_Ioi.mpr; have J : 0<1-x*y := (by linarith); positivity)
    (show ((a:ℝ)*(c:ℝ))^2+3*(1-(a:ℝ)*(c:ℝ))^2∈Ioi (0:ℝ) by
      apply Set.mem_Ioi.mpr; have J : 0<1-(a:ℝ)*(c:ℝ) := (by linarith); positivity) K
  have hx' : x∈Icc (1/2:ℝ) 1 := ⟨A.trans hx.1,hx.2.trans B⟩
  have hy' : y∈Icc (1/2:ℝ) 1 := ⟨E.trans hy.1,hy.2.trans D⟩
  have Hhalf : (2:ℝ)⁻¹ = 1/2 := by norm_num
  have Hx : h (b:ℝ)≤h x := by
    simp only [FranklV22ShiftLateScalar.h_eq_bin]
    apply (show AntitoneOn binEntropy (Icc (1/2:ℝ) 1) by rw [← Hhalf]; exact binEntropy_strictAntiOn.antitoneOn) hx' ⟨hx'.1.trans hx.2,B⟩ hx.2
  have Hy : h (d:ℝ)≤h y := by
    simp only [FranklV22ShiftLateScalar.h_eq_bin]
    apply (show AntitoneOn binEntropy (Icc (1/2:ℝ) 1) by rw [← Hhalf]; exact binEntropy_strictAntiOn.antitoneOn) hy' ⟨hy'.1.trans hy.2,D⟩ hy.2
  have hxH : 0≤h x := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg x0 hx'.2
  have hyH : 0≤h y := by
    rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg y0 hy'.2
  have VX := (mul_le_mul_of_nonneg_left ((bounded_h b hB).1.trans Hx) (sub_nonneg.mpr D)).trans
    (mul_le_mul_of_nonneg_right (show 1-(d:ℝ)≤1-y by linarith [hy.2]) hxH)
  have VY := (mul_le_mul_of_nonneg_left ((bounded_h d hD).1.trans Hy) (sub_nonneg.mpr B)).trans
    (mul_le_mul_of_nonneg_right (show 1-(b:ℝ)≤1-x by linarith [hx.2]) hyH)
  have VXY := mul_le_mul_of_nonneg_left (add_le_add VX VY) wx
  have T := (Rat.cast_le (K:=ℝ)).mpr S
  push_cast at T
  unfold V
  exact HR.trans (Hlog.trans (T.trans VXY))
#print axioms cert_sound
end FranklV22YZEndpointCompact
namespace FranklV22YZEndpointCompact
open Real Set
theorem skip_sound (a c : ℚ) (S : decide (1/2≤a ∧ 1/2≤c ∧ 1/2≤a*c)=true)
    (x y : ℝ) (hx : (a:ℝ)≤x) (hy : (c:ℝ)≤y) (hp : x*y<1/2) : False := by
  obtain ⟨A,C,D⟩ := of_decide_eq_true S
  have A' : 1/2≤(a:ℝ) := by have T := (Rat.cast_le (K:=ℝ)).2 A; push_cast at T; exact T
  have C' : 1/2≤(c:ℝ) := by have T := (Rat.cast_le (K:=ℝ)).2 C; push_cast at T; exact T
  have D' : 1/2≤(a:ℝ)*(c:ℝ) := by have T := (Rat.cast_le (K:=ℝ)).2 D; push_cast at T; exact T
  have LE := mul_le_mul hx hy (show 0≤(c:ℝ) by linarith) (show 0≤x by linarith)
  linarith

theorem leaf_sound (a b c d W : ℚ)
    (H : (decide (1/2≤a ∧ 1/2≤c ∧ 1/2≤a*c) || cert a b c d W)=true)
    (x y : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hp : x*y<1/2) :
    log ((x*y)^2+3*(1-x*y)^2) ≤ (1-(W:ℝ))*V x y := by
  rw [Bool.or_eq_true] at H
  exact H.elim (fun H => (skip_sound a c H x y hx.1 hy.1 hp).elim)
    (fun H => cert_sound a b c d W H x y hx hy hp)

theorem check_sound (n : Nat) (a b c d W : ℚ) (C : check n a b c d W=true)
    (x y : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hp : x*y<1/2) :
    log ((x*y)^2+3*(1-x*y)^2) ≤ (1-(W:ℝ))*V x y := by
  induction n generalizing a b c d with
  | zero => exact leaf_sound _ _ _ _ _ C x y hx hy hp
  | succ n ih =>
    rw [check] at C
    split at C
    · rename_i B
      exact leaf_sound _ _ _ _ _ B x y hx hy hp
    · split at C
      · rw [Bool.and_eq_true] at C
        rename_i H'
        by_cases T : x≤(((a+b)/2:ℚ):ℝ)
        · exact ih _ _ _ _ C.1 ⟨hx.1,T⟩ hy 
        · exact ih _ _ _ _ C.2 ⟨(le_of_not_ge T),hx.2⟩ hy
      · rw [Bool.and_eq_true] at C
        rename_i H'
        by_cases T : y≤(((c+d)/2:ℚ):ℝ)
        · exact ih _ _ _ _ C.1 hx ⟨hy.1,T⟩
        · exact ih _ _ _ _ C.2 hx ⟨(le_of_not_ge T),hy.2⟩
end FranklV22YZEndpointCompact

namespace FranklV22YZEndpointCompact
open Real Set
structure Band where
  l : ℚ
  r : ℚ
  w : ℚ
def bands : List Band := [
  ⟨0.50,0.55,0.20⟩,⟨0.55,0.59,0.32⟩,⟨0.59,0.62,0.43⟩,
  ⟨0.62,0.66,0.50⟩,⟨0.66,0.69,0.75⟩,⟨0.69,0.708,0.90⟩,
  ⟨0.708,0.99,1⟩]
noncomputable def weight (x : ℝ) : ℝ :=
  if x<0.50 then 0 else if x<0.55 then 0.20 else if x<0.59 then 0.32 else
  if x<0.62 then 0.43 else if x<0.66 then 0.50 else if x<0.69 then 0.75 else
  if x<0.708 then 0.90 else 1
theorem band_fits (x : ℝ) (hx : x∈Icc (0.50:ℝ) 0.99) :
    ∃ b∈bands, x∈Icc (b.l:ℝ) (b.r:ℝ) ∧ weight x=(b.w:ℝ) := by
  unfold weight
  split_ifs with H0 H1 H2 H3 H4 H5 H6
  · exact (not_lt_of_ge hx.1 H0).elim
  · refine ⟨bands[0],by simp [bands],⟨?_,?_⟩,?_⟩
    all_goals norm_num [bands] at *
    all_goals linarith only [hx.1,hx.2,H1]
  · refine ⟨bands[1],by simp [bands],⟨?_,?_⟩,?_⟩
    all_goals norm_num [bands] at *
    all_goals linarith only [hx.1,hx.2,H1,H2]
  · refine ⟨bands[2],by simp [bands],⟨?_,?_⟩,?_⟩
    all_goals norm_num [bands] at *
    all_goals linarith only [hx.1,hx.2,H2,H3]
  · refine ⟨bands[3],by simp [bands],⟨?_,?_⟩,?_⟩
    all_goals norm_num [bands] at *
    all_goals linarith only [hx.1,hx.2,H3,H4]
  · refine ⟨bands[4],by simp [bands],⟨?_,?_⟩,?_⟩
    all_goals norm_num [bands] at *
    all_goals linarith only [hx.1,hx.2,H4,H5]
  · refine ⟨bands[5],by simp [bands],⟨?_,?_⟩,?_⟩
    all_goals norm_num [bands] at *
    all_goals linarith only [hx.1,hx.2,H5,H6]
  · refine ⟨bands[6],by simp [bands],⟨?_,?_⟩,?_⟩
    all_goals norm_num [bands] at *
    all_goals linarith only [hx.1,hx.2,H6]
set_option maxHeartbeats 0 in
theorem all_band_pairs : bands.all (fun u => bands.all (fun v => check 14 u.l u.r v.l v.r (u.w*v.w))) = true := by
  native_decide
theorem exact_compact_discount (x y : ℝ) (hx : x∈Icc (0.50:ℝ) 0.99) (hy : y∈Icc (0.50:ℝ) 0.99)
    (hp : x*y<1/2) :
    log ((x*y)^2+3*(1-x*y)^2) ≤ (1-weight x*weight y)*V x y := by
  obtain ⟨a,ha,ax,eX⟩ := band_fits x hx
  obtain ⟨b,hb,by',eY⟩ := band_fits y hy
  have C := List.all_eq_true.mp (List.all_eq_true.mp all_band_pairs _ ha) _ hb
  have H := check_sound _ _ _ _ _ _ C x y ax by' hp
  rwa [eX,eY,← Rat.cast_mul]
#print axioms exact_compact_discount
end FranklV22YZEndpointCompact
namespace FranklV22YZEndpointTail
open Real FranklV22ShiftEntropyConcave
theorem log100_ge : (4:ℝ) ≤ Real.log 100 := by
  have H := (FranklV22ShiftRatLog.directed_log 100 (by norm_num) (by decide +kernel)).1
  have L : (4:ℚ) ≤ FranklV22ShiftRatLog.lower 100 := by decide +kernel
  exact (by exact_mod_cast L : (4:ℝ) ≤ (FranklV22ShiftRatLog.lower 100:ℝ)).trans H
theorem tail_discount (x y : ℝ) (hx : 0.50≤x) (hy : 0.99≤y) (hy₁ : y≤1)
    (hxy : x*y<0.5) :
    Real.log ((x*y)^2+3*(1-x*y)^2) ≤ 0.8*((1-y)*h x + (1-x)*h y) := by
  have hy0 : 0<y := by linarith
  have hx0 : 0<x := by linarith
  have hxy0 : 0<x*y := mul_pos hx0 hy0
  have hxylo : 0.495≤x*y := by
    have P := mul_le_mul_of_nonneg_right hx hy0.le
    linarith
  have hxx : x<0.50/0.99 := (lt_div_iff₀ (by norm_num : (0:ℝ)<0.99)).2
    ((mul_le_mul_of_nonneg_left hy hx0.le).trans_lt (by linarith [hxy]))
  have hx1 : x≤1 := by linarith
  have hxyfactor : 1-2*(x*y)≤1-y := by
    have P := mul_le_mul_of_nonneg_right hx hy0.le
    linarith
  have hcost₁ := Real.log_le_sub_one_of_pos
    (show 0<(x*y)^2+3*(1-x*y)^2 by positivity)
  have hcost₂ : 2*(1-2*(x*y))*(1-x*y)≤1.01*(1-y) := by
    have A := mul_le_mul_of_nonneg_right hxyfactor (show 0≤1-x*y by linarith)
    have B := mul_le_mul_of_nonneg_left (show 1-x*y≤0.505 by linarith) (show 0≤1-y by linarith)
    nlinarith only [A,B]
  have hhx : 0≤h x := by
    unfold h
    have A := Real.log_nonpos hx0.le hx1
    have B := Real.log_nonpos (show 0≤1-x by linarith) (show 1-x≤1 by linarith)
    have C := mul_nonpos_of_nonneg_of_nonpos hx0.le A
    have D := mul_nonpos_of_nonneg_of_nonpos (show 0≤1-x by linarith) B
    linarith
  have hhy : 4*(1-y)≤h y := by
    rcases eq_or_lt_of_le hy₁ with rfl|hy₁'
    · norm_num [h]
    have A := Real.log_nonpos hy0.le hy₁
    have B := mul_nonpos_of_nonneg_of_nonpos hy0.le A
    have C := Real.strictMonoOn_log.monotoneOn (show 1-y∈Set.Ioi 0 by exact sub_pos.mpr hy₁')
      (show (0.01:ℝ)∈Set.Ioi 0 by norm_num) (show 1-y≤0.01 by linarith)
    have D : Real.log (0.01:ℝ) = -Real.log 100 := by
      rw [show (0.01:ℝ)=(100:ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [D] at C
    have E := mul_le_mul_of_nonneg_left (show Real.log (1-y)≤-4 by linarith [log100_ge])
      (show 0≤1-y by linarith)
    unfold h
    linarith
  have V₁ := mul_le_mul_of_nonneg_left hhy (show 0≤1-x by linarith)
  have V₂ := mul_le_mul_of_nonneg_right (show (1.01:ℝ)≤0.8*(1-x)*4 by linarith) (show 0≤1-y by linarith)
  have V₃ := mul_nonneg (show 0≤1-y by linarith) hhx
  nlinarith only [hcost₁,hcost₂,V₁,V₂,V₃]
#print axioms tail_discount
end FranklV22YZEndpointTail

namespace FranklV22YZEndpointCompact
open Real Set Finset FranklV22ShiftEntropyConcave
noncomputable def endpointFeature (x : ℝ) := weight x*sqrt ((1-x)*h x)
noncomputable def switchCost (p : ℝ) := if p<1/2 then log (p^2+3*(1-p)^2) else 0
theorem weight_range (x : ℝ) : 0≤weight x ∧ weight x≤1 := by
  unfold weight
  split_ifs <;> norm_num
theorem extreme_weight (x y : ℝ) (hx : 0.50≤x) (hy : 0.99≤y) (hp : x*y<1/2) :
    weight x*weight y=0.20 := by
  have A : x<0.55 := by
    by_contra! H
    have P := mul_le_mul H hy (by linarith : (0:ℝ)≤0.99) (by linarith : 0≤x)
    linarith
  simp [weight,not_lt_of_ge hx,A,show ¬y<0.50 by linarith,show ¬y<0.55 by linarith,
    show ¬y<0.59 by linarith,show ¬y<0.62 by linarith,show ¬y<0.66 by linarith,
    show ¬y<0.69 by linarith,show ¬y<0.708 by linarith]
theorem absolute_discount (x y : ℝ) (hx : x∈Icc (0.50:ℝ) 1) (hy : y∈Icc (0.50:ℝ) 1)
    (hp : x*y<1/2) :
    switchCost (x*y) ≤ (1-weight x*weight y)*V x y := by
  rw [switchCost,if_pos hp]
  by_cases Y : (0.99:ℝ)≤y
  · rw [extreme_weight x y hx.1 Y hp]
    have H := FranklV22YZEndpointTail.tail_discount x y hx.1 Y hy.2 (by linarith)
    unfold V
    convert H using 1 <;> ring
  · by_cases X : (0.99:ℝ)≤x
    · have H := FranklV22YZEndpointTail.tail_discount y x hy.1 X hx.2 (by rw [mul_comm]; linarith)
      have T := extreme_weight y x hy.1 X (by rwa [mul_comm])
      rw [mul_comm (weight x),T]
      unfold V
      convert H using 1 <;> ring
    · exact exact_compact_discount x y ⟨hx.1,le_of_not_ge X⟩ ⟨hy.1,le_of_not_ge Y⟩ hp

theorem quadratic_support_pointwise (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    2*endpointFeature x*endpointFeature y ≤ max 0 (V x y-switchCost (x*y)) := by
  by_cases A : x<0.50
  · simp [endpointFeature,weight,A,le_max_left]
  by_cases B : y<0.50
  · simp [endpointFeature,weight,B,le_max_left]
  have hxH : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg hx.1 hx.2
  have hyH : 0≤h y := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg hy.1 hy.2
  have U : 0≤(1-y)*h x := mul_nonneg (sub_nonneg.mpr hy.2) hxH
  have W : 0≤(1-x)*h y := mul_nonneg (sub_nonneg.mpr hx.2) hyH
  have Hprod : sqrt ((1-x)*h x)*sqrt ((1-y)*h y) =
      sqrt ((1-y)*h x)*sqrt ((1-x)*h y) := by
    rw [←Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hx.2) hxH), ←Real.sqrt_mul U]
    congr 1
    ring
  have T : 2*(sqrt ((1-y)*h x)*sqrt ((1-x)*h y)) ≤ V x y := by
    unfold V
    nlinarith only [sq_nonneg (sqrt ((1-y)*h x)-sqrt ((1-x)*h y)),sq_sqrt U,sq_sqrt W]
  have hw := mul_nonneg (weight_range x).1 (weight_range y).1
  have hw' : weight x*weight y≤1 := mul_le_one₀ (weight_range x).2 (weight_range y).1 (weight_range y).2
  have M := mul_le_mul_of_nonneg_left T hw
  have D : switchCost (x*y) ≤ (1-weight x*weight y)*V x y := by
    by_cases hp : x*y<1/2
    · exact absolute_discount x y ⟨le_of_not_gt A,hx.2⟩ ⟨le_of_not_gt B,hy.2⟩ hp
    · rw [switchCost,if_neg hp]
      exact mul_nonneg (sub_nonneg.mpr hw') (add_nonneg U W)
  apply le_max_of_le_right
  unfold endpointFeature
  rw [show 2*(weight x*sqrt ((1-x)*h x))*(weight y*sqrt ((1-y)*h y))=
      (weight x*weight y)*(2*(sqrt ((1-x)*h x)*sqrt ((1-y)*h y))) by ring,Hprod]
  nlinarith only [D,M]

theorem actual_quadratic_receiver {I : Type*} [Fintype I] (w x : I→ℝ) (J : I→I→ℝ)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hBB : ∀ i k,max 0 (V (x i) (x k)-switchCost (x i*x k))≤J i k) :
    2*(∑ i,w i*endpointFeature (x i))^2 ≤ ∑ i,∑ k,w i*w k*J i k := by
  have H : ∀ i k,w i*w k*(2*endpointFeature (x i)*endpointFeature (x k))≤w i*w k*J i k :=
    fun i k => mul_le_mul_of_nonneg_left ((quadratic_support_pointwise _ _ (hx i) (hx k)).trans (hBB i k))
      (mul_nonneg (hw i) (hw k))
  calc
    _ = ∑ i,∑ k,w i*w k*(2*endpointFeature (x i)*endpointFeature (x k)) := by
      rw [pow_two,mul_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [←mul_assoc,mul_sum,sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun k _ => H i k
#print axioms actual_quadratic_receiver
end FranklV22YZEndpointCompact

namespace FranklV22YZEndpointBB
open Real Set Finset FranklV22ShiftEntropyConcave FranklV22YZEndpointCompact
def om (x : ℝ) (b : Bool) := if b then 1-x else x
def q (x y : ℝ) (u v : Bool) := om x u * om y v
def unionPr (x y : ℝ) (t : Bool) := if t then 1-x*y else x*y
noncomputable def ratio (x y : ℝ) (u v : Bool) (arm : Bool) :=
  unionPr x y (u || v) / (if arm then om y v else om x u)
noncomputable def moment (x y : ℝ) (s t : Bool) := ∑ u : Bool,∑ v : Bool,
  q x y u v * (if s then ratio x y u v false else 1) * (if t then ratio x y u v true else 1)
theorem moment_bb_evaluations (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    moment x y false false=1 ∧
    moment x y true false=1+(1-y)*(1-2*x*y) ∧
    moment x y false true=1+(1-x)*(1-2*x*y) ∧
    moment x y true true=(x*y)^2+3*(1-x*y)^2 := by
  have x0 := hx.1.ne'; have y0 := hy.1.ne'
  have x1 : 1-x≠0 := (sub_pos.mpr hx.2).ne'
  have y1 : 1-y≠0 := (sub_pos.mpr hy.2).ne'
  simp [moment,Fintype.sum_bool,q,ratio,unionPr,om]
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · field_simp [x0,x1]; ring
  · field_simp [y0,y1]; ring
  · field_simp [x0,y0,x1,y1]; ring
#print axioms moment_bb_evaluations
end FranklV22YZEndpointBB
namespace FranklV22YZEndpointBB
open Real Set FranklV22YZEndpointCompact
theorem bb_cost_dominates (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (s t : Bool) :
    Real.log (moment x y s t) ≤ switchCost (x*y) := by
  obtain ⟨M0,Ms,Mt,M2⟩ := moment_bb_evaluations x y hx hy
  have Y : x*y≤y := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2.le) hy.1.le]
  have X : x*y≤x := by nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2.le) hx.1.le]
  have P : x*y<1 := Y.trans_lt hy.2
  have P0 : 0<x*y := mul_pos hx.1 hy.1
  have Hpos : 0 < (x*y)^2+3*(1-x*y)^2 := by positivity
  have HPs : 0<1+(1-y)*(1-2*x*y) := by
    have G := mul_pos (sub_pos.mpr hy.2) (show 0<2*(1-x*y) by linarith)
    linarith only [G,hy.1]
  have HPt : 0<1+(1-x)*(1-2*x*y) := by
    have G := mul_pos (sub_pos.mpr hx.2) (show 0<2*(1-x*y) by linarith)
    linarith only [G,hx.1]
  by_cases H : x*y<1/2
  · rw [switchCost,if_pos H]
    have D1 : 1 ≤ (x*y)^2+3*(1-x*y)^2 := by
      have A := mul_nonneg (show 0≤1-2*(x*y) by linarith) (show 0≤1-x*y by linarith)
      nlinarith only [A]
    have Ds : 1+(1-y)*(1-2*x*y)≤(x*y)^2+3*(1-x*y)^2 := by
      have A := mul_le_mul_of_nonneg_right (show 1-y≤2*(1-x*y) by linarith) (show 0≤1-2*(x*y) by linarith)
      nlinarith only [A]
    have Dt : 1+(1-x)*(1-2*x*y)≤(x*y)^2+3*(1-x*y)^2 := by
      have A := mul_le_mul_of_nonneg_right (show 1-x≤2*(1-x*y) by linarith) (show 0≤1-2*(x*y) by linarith)
      nlinarith only [A]
    cases s <;> cases t
    · rw [M0]; exact log_le_log zero_lt_one D1
    · rw [Mt]; exact log_le_log HPt Dt
    · rw [Ms]; exact log_le_log HPs Ds
    · rw [M2]
  · rw [switchCost,if_neg H]
    have L : 1/2≤x*y := le_of_not_gt H
    have Ds : 1+(1-y)*(1-2*x*y)≤1 := by
      have A := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2.le) (show 1-2*(x*y)≤0 by linarith)
      nlinarith only [A]
    have Dt : 1+(1-x)*(1-2*x*y)≤1 := by
      have A := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2.le) (show 1-2*(x*y)≤0 by linarith)
      nlinarith only [A]
    have D2 : (x*y)^2+3*(1-x*y)^2≤1 := by
      have A := mul_nonpos_of_nonpos_of_nonneg (show 1-2*(x*y)≤0 by linarith) (show 0≤1-x*y by linarith)
      nlinarith only [A]
    cases s <;> cases t
    · rw [M0,log_one]
    · rw [Mt]; exact log_nonpos HPt.le Dt
    · rw [Ms]; exact log_nonpos HPs.le Ds
    · rw [M2]; exact log_nonpos Hpos.le D2
#print axioms bb_cost_dominates
end FranklV22YZEndpointBB
namespace FranklV22YZEndpointBB
open Real Set Finset FranklV22ShiftEntropyConcave FranklV22YZEndpointCompact
noncomputable def condUnion (x y : ℝ) (u v arm : Bool) :=
  if arm then if u then 1 else om y v else if v then 1 else om x u
noncomputable def fB (x y : ℝ) (u v arm : Bool) :=
  log (condUnion x y u v arm / (if arm then om y v else om x u))
noncomputable def fA (x y : ℝ) (u v arm : Bool) :=
  log (condUnion x y u v arm / unionPr x y (u || v))
noncomputable def meanBB (x y : ℝ) := ∑ u : Bool,∑ v : Bool,
  q x y u v*(fB x y u v false+fB x y u v true)
theorem exact_BB_mean (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    meanBB x y=V x y := by
  have x0 := hx.1.ne'; have y0 := hy.1.ne'
  have x1 : 1-x≠0 := (sub_pos.mpr hx.2).ne'
  have y1 : 1-y≠0 := (sub_pos.mpr hy.2).ne'
  simp [meanBB,V,h, Fintype.sum_bool,q,fB,condUnion,om,x0,y0,x1,y1,one_div,log_inv]
  ring

theorem exact_switch_ratio (x y : ℝ) (u v arm : Bool)
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    exp (fB x y u v arm - fA x y u v arm)=ratio x y u v arm := by
  have H (t p z : ℝ) (ht : 0<t) (hp : 0<p) (hz : 0<z) :
      exp (log (t/p)-log (t/z))=z/p := by
    rw [exp_sub,exp_log (div_pos ht hp),exp_log (div_pos ht hz)]
    field_simp [ht.ne',hp.ne',hz.ne']
    ring
  have p0 := mul_pos hx.1 hy.1
  have p1 : 0<1-x*y := by
    have J := mul_lt_mul_of_pos_right hx.2 hy.1
    linarith [hy.2]
  cases u <;> cases v <;> cases arm <;> apply H <;>
    simp [condUnion,unionPr,om] <;> linarith [hx.1,hx.2,hy.1,hy.2]
#print axioms exact_BB_mean
#print axioms exact_switch_ratio
end FranklV22YZEndpointBB
namespace FranklV22YZEndpointBB
open Real Set Finset FranklV22ShiftEntropyConcave FranklV22YZEndpointCompact
abbrev Choices := Bool × Bool
noncomputable def assigned (x y : ℝ) (u v : Bool) (selected reference : Choices) :=
  (if selected.1 then (if reference.1 then fA x y u v false else fB x y u v false) else 0)+
  (if selected.2 then (if reference.2 then fA x y u v true else fB x y u v true) else 0)
noncomputable def switch (x y : ℝ) (selected reference alternate : Choices) :=
  ∑ u : Bool,∑ v : Bool,q x y u v*exp (assigned x y u v selected reference-assigned x y u v selected alternate)
def bothChoices : List Choices := [(false,false),(false,true),(true,false),(true,true)]
noncomputable def cost (x y : ℝ) (selected reference : Choices) :=
  log ((bothChoices.map (switch x y selected reference)).foldl max 0)
noncomputable def score (x y : ℝ) (selected reference : Choices) :=
  (∑ u : Bool,∑ v : Bool,q x y u v*assigned x y u v selected reference)-cost x y selected reference
noncomputable def Jpair (x y : ℝ) :=
  (bothChoices.flatMap (fun s => bothChoices.map (score x y s))).foldl max 0
theorem switch_BB (x y : ℝ) (s t : Bool) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    switch x y (true,true) (false,false) (s,t)=moment x y s t := by
  unfold switch moment
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have E (a b c d : ℝ) : a+b-(c+d)=(a-c)+(b-d) := by ring
  cases s <;> cases t <;> simp [assigned,E,exp_add,exact_switch_ratio _ _ _ _ _ hx hy,mul_assoc]
theorem fold_max_base {α : Type*} [LinearOrder α] (s : List α) (z : α) :
    z≤s.foldl max z := by
  induction s generalizing z with
  | nil => exact le_rfl
  | cons a s ih =>
    change z≤s.foldl max (max z a)
    exact (le_max_left z a).trans (ih _)
theorem fold_max_contains {α : Type*} [LinearOrder α] (s : List α) (z x : α) (h : x∈s) :
    x≤s.foldl max z := by
  induction s generalizing z with
  | nil => simp at h
  | cons a s ih =>
    simp only [List.foldl_cons,List.mem_cons] at *
    rcases h with rfl|h
    · exact (le_max_right z x).trans (fold_max_base _ _)
    · exact ih _ h
theorem folded_BB_cost (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    cost x y (true,true) (false,false)=switchCost (x*y) := by
  obtain ⟨M0,Ms,Mt,M2⟩ := moment_bb_evaluations x y hx hy
  have Y : x*y≤y := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2.le) hy.1.le]
  have X : x*y≤x := by nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2.le) hx.1.le]
  have P : x*y<1 := Y.trans_lt hy.2
  unfold cost bothChoices
  simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,switch_BB _ _ _ _ hx hy,M0,Ms,Mt,M2,
    max_eq_right (show (0:ℝ)≤1 by norm_num)]
  by_cases D : x*y<1/2
  · rw [switchCost,if_pos D]
    have DL := show 0≤1-2*(x*y) by linarith
    have D1 : (1:ℝ)≤(x*y)^2+3*(1-x*y)^2 := by
      nlinarith only [mul_nonneg DL (show 0≤1-x*y by linarith)]
    have Ds : 1+(1-y)*(1-2*x*y)≤(x*y)^2+3*(1-x*y)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 1-y≤2*(1-x*y) by linarith) DL]
    have Dt : 1+(1-x)*(1-2*x*y)≤(x*y)^2+3*(1-x*y)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 1-x≤2*(1-x*y) by linarith) DL]
    rw [max_eq_right (max_le (max_le D1 Dt) Ds)]
  · rw [switchCost,if_neg D]
    have DL := show 1-2*(x*y)≤0 by linarith [le_of_not_gt D]
    have Ds : 1+(1-y)*(1-2*x*y)≤1 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2.le) DL]
    have Dt : 1+(1-x)*(1-2*x*y)≤1 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2.le) DL]
    have D2 : (x*y)^2+3*(1-x*y)^2≤1 := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg DL (show 0≤1-x*y by linarith)]
    rw [max_eq_left Dt,max_eq_left Ds,max_eq_left D2,log_one]

theorem original_BB_subchoice (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    max 0 (V x y-switchCost (x*y))≤Jpair x y := by
  have U : 0≤Jpair x y := by unfold Jpair; exact fold_max_base _ _
  have M : score x y (true,true) (false,false)≤Jpair x y := by
    apply fold_max_contains
    apply List.mem_flatMap.mpr
    refine ⟨(true,true),by simp [bothChoices],?_⟩
    apply List.mem_map.mpr
    exact ⟨(false,false),by simp [bothChoices],rfl⟩
  have E : score x y (true,true) (false,false)=V x y-switchCost (x*y) := by
    unfold score
    rw [folded_BB_cost x y hx hy,←exact_BB_mean x y hx hy]
    rfl
  rw [←E]
  exact max_le U M
#print axioms original_BB_subchoice
end FranklV22YZEndpointBB
namespace FranklV22YZEndpointBB
open Real Set Finset FranklV22YZEndpointCompact FranklV22ShiftEntropyConcave
theorem quadratic_original_pair (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    2*endpointFeature x*endpointFeature y ≤ Jpair x y := by
  have hJ : 0≤Jpair x y := by unfold Jpair; exact fold_max_base _ _
  have F0 : endpointFeature 0=0 := by norm_num [endpointFeature,h]
  have F1 : endpointFeature 1=0 := by norm_num [endpointFeature]
  by_cases X0 : x=0
  · simpa [X0,F0,F1] using hJ
  by_cases X1 : x=1
  · simpa [X1,F0,F1] using hJ
  by_cases Y0 : y=0
  · simpa [Y0,F0,F1] using hJ
  by_cases Y1 : y=1
  · simpa [Y1,F0,F1] using hJ
  exact (quadratic_support_pointwise x y hx hy).trans
    (original_BB_subchoice x y ⟨lt_of_le_of_ne hx.1 (Ne.symm X0),lt_of_le_of_ne hx.2 X1⟩
      ⟨lt_of_le_of_ne hy.1 (Ne.symm Y0),lt_of_le_of_ne hy.2 Y1⟩)
theorem quadratic_original_receiver {I : Type*} [Fintype I] (w x : I→ℝ)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    2*(∑ i,w i*endpointFeature (x i))^2 ≤ ∑ i,∑ k,w i*w k*Jpair (x i) (x k) := by
  calc
    _ = ∑ i,∑ k,w i*w k*(2*endpointFeature (x i)*endpointFeature (x k)) := by
      rw [pow_two,mul_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [←mul_assoc,mul_sum,sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (quadratic_original_pair _ _ (hx i) (hx k)) (mul_nonneg (hw i) (hw k))
#print axioms quadratic_original_receiver
end FranklV22YZEndpointBB
