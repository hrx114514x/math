import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace Pratt
noncomputable section

/-- Exact full-power-of-two endpoints in a logarithmic interval.
Integer rounding loses at most log 4 in its log–log width. -/
theorem pratt_seed_full_dyad_rounding (u v : ℝ) (hu : Real.log 2≤u) (hv : 4*u≤v) :
    let a := ⌈u/Real.log 2⌉₊
    let b := ⌊v/Real.log 2⌋₊
    0<a ∧ a≤b ∧
    Real.log v-Real.log u-Real.log 4 ≤ Real.log (b:ℝ)-Real.log (a:ℝ) ∧
    ∀ i : ℕ, a ≤ i → i < b →
      Real.exp u ≤ ((2^i:ℕ):ℝ) ∧ ((2^(i+1):ℕ):ℝ) ≤ Real.exp v := by
  dsimp only
  let l := Real.log 2
  let a := ⌈u/l⌉₊
  let b := ⌊v/l⌋₊
  have hl : 0<l := Real.log_pos (by norm_num)
  have hu0 : 0<u := hl.trans_le hu
  have hv0 : 0<v := (show 0<4*u by positivity).trans_le hv
  have hU : 1≤u/l := (le_div_iff₀ hl).mpr (by simpa [l] using hu)
  have hV : 4*(u/l)≤v/l := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hv hl.le
  have hA₁ : u/l≤(a:ℝ) := Nat.le_ceil _
  have hA₂ : (a:ℝ)≤2*(u/l) := by
    have h := Nat.ceil_lt_add_one (show 0≤u/l by positivity)
    change (a:ℝ)<u/l+1 at h
    linarith only [h,hU]
  have hB₁ : v/(2*l)≤(b:ℝ) := by
    have h := Nat.lt_floor_add_one (v/l)
    change v/l<(b:ℝ)+1 at h
    have he : v/(2*l)=v/l/2 := by rw [mul_comm 2 l, div_div]
    rw [he]
    linarith only [h,hU,hV]
  have hB₂ : (b:ℝ)≤v/l := Nat.floor_le (by positivity)
  have ha0 : (0:ℝ)<a := by linarith only [hA₁,hU]
  have hb0 : (0:ℝ)<b := (show 0<v/(2*l) by positivity).trans_le hB₁
  have hab : (a:ℝ)≤b := by
    have h : v/(2*l)=v/l/2 := by rw [mul_comm 2 l, div_div]
    rw [h] at hB₁
    linarith only [hA₂,hB₁,hV]
  refine ⟨by exact_mod_cast ha0, by exact_mod_cast hab,?_,?_⟩
  · have h := Real.log_le_log (show 0<v/(2*l) by positivity) hB₁
    have h' := Real.log_le_log ha0 hA₂
    rw [Real.log_div hv0.ne' (by positivity : (2*l)≠0),Real.log_mul (by norm_num)
      hl.ne'] at h
    rw [Real.log_mul (by norm_num) (by positivity : u/l≠0),
      Real.log_div hu0.ne' hl.ne'] at h'
    have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring
    rw [h4]
    linarith only [h,h']
  · intro i hi hj
    have hi' : (a:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
    have hj' : ((i+1:ℕ):ℝ) ≤ (b:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have h₁ : u≤(i:ℝ)*l := (div_le_iff₀ hl).mp (hA₁.trans hi')
    have h₂ : ((i+1:ℕ):ℝ)*l≤v := (le_div_iff₀ hl).mp (hj'.trans hB₂)
    constructor
    · rw [show ((2^i:ℕ):ℝ)=Real.exp ((i:ℝ)*l) by push_cast; rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr h₁
    · rw [show ((2^(i+1):ℕ):ℝ)=Real.exp (((i+1:ℕ):ℝ)*l) by rw [Real.exp_nat_mul, show l = Real.log 2 from rfl,Real.exp_log (by norm_num),Nat.cast_pow]; norm_num]
      exact Real.exp_le_exp.mpr h₂

#print axioms pratt_seed_full_dyad_rounding
/-- The source inner band [exp(L^(1−2η)),P^(1/10)] has
a full-dyad log–log width at least ηT/2, with L=exp T. -/
theorem pratt_seed_source_inner_band_rounding (M : ℕ) (η T : ℝ)
    (hη : 0≤η) (hη' : η≤1/2) (hT : 0≤T) (hBig : 2*Real.log 80≤η*T)
    (hM : Real.exp (Real.exp ((1-η)*T))/2≤(M:ℝ)) :
    let u := Real.exp ((1-2*η)*T)
    let v := Real.log (M:ℝ)/10
    let a := ⌈u/Real.log 2⌉₊
    let b := ⌊v/Real.log 2⌋₊
    0<a ∧ a≤b ∧ η*T/2≤Real.log (b:ℝ)-Real.log (a:ℝ) ∧
    ∀ i : ℕ, a ≤ i → i < b →
      Real.exp u ≤ ((2^i:ℕ):ℝ) ∧ ((2^(i+1):ℕ):ℝ) ≤ Real.exp v := by
  dsimp only
  let u := Real.exp ((1-2*η)*T)
  let w := Real.exp ((1-η)*T)
  let v := Real.log (M:ℝ)/10
  have hu1 : 1≤u := Real.one_le_exp (mul_nonneg (by linarith only [hη']) hT)
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2≤u := by calc
    _ ≤ 2-1 := Real.log_le_sub_one_of_pos (by norm_num)
    _ ≤ u := by linarith
  have hw : u*Real.exp (η*T)=w := by
    unfold u w
    rw [←Real.exp_add]
    congr 1
    ring
  have h80 : Real.log 80≤η*T := by
    have : 0<Real.log 80 := Real.log_pos (by norm_num)
    linarith
  have h80e : 80≤Real.exp (η*T) := by
    rw [←Real.exp_log (show (0:ℝ)<80 by norm_num)]
    exact Real.exp_le_exp.mpr h80
  have hw80 : 80*u≤w := by
    rw [←hw,mul_comm 80 u]
    exact mul_le_mul_of_nonneg_left h80e (by linarith)
  have wpos : 0<w := by linarith only [hu1,hw80]
  have hMpos : (0:ℝ)<M := (show 0<Real.exp w/2 by positivity).trans_le hM
  have hLog := Real.log_le_log (show 0<Real.exp w/2 by positivity) hM
  rw [Real.log_div (by positivity : Real.exp w≠0) (by norm_num),Real.log_exp] at hLog
  have hVW : w/20≤v := by
    dsimp [v]
    linarith only [hLog,hw80,hu,hu1]
  have hv : 4*u≤v := by linarith only [hw80,hVW]
  obtain ⟨ha,hab,hGap,hEnds⟩ := pratt_seed_full_dyad_rounding u v hu hv
  have hB := Real.log_le_log (show 0<w/20 by positivity) hVW
  rw [Real.log_div wpos.ne' (by norm_num)] at hB
  have h20 : Real.log 20 + Real.log 4 = Real.log 80 := by
    rw [←Real.log_mul (by norm_num : (20:ℝ)≠0) (by norm_num : (4:ℝ)≠0)]
    norm_num
  have hWlog : Real.log w-Real.log u=η*T := by
    dsimp [w,u]
    rw [Real.log_exp, Real.log_exp]
    ring
  exact ⟨ha,hab,by linarith only [hB,hGap,h20,hWlog,hBig],hEnds⟩

#print axioms pratt_seed_source_inner_band_rounding

end
end Pratt

