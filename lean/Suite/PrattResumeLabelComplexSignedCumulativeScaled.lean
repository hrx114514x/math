import Suite.PrattResumeLabelGenericSignedDyadCumulative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_complex_dyadic_log_scaled (C : ℝ) (hC : 0≤C) (d : ℝ) (hd : 0≤d) :
    ∀ᶠ u : ℝ in atTop, let N := ⌊Real.exp u⌋₊
      let T := ⌈Real.exp u/u^4⌉₊
      ∀ (f : ℕ→ℂ) (W : ℂ) (A : ℝ), 0≤A →
        (∀ p≤N, ‖f p‖≤C*u^2) → ‖W‖≤C*u^2 →
        (∀ X : ℕ,T≤X→2*X≤N→‖(∑ p∈Finset.Icc (X+1) (2*X),f p)-(X:ℂ)*W‖≤(X:ℝ)*(A*u^d)) →
        ‖(Real.exp (-u):ℂ)*(∑ p∈Finset.Icc 1 N,f p)-W‖≤(A+1+9*C)*u^d := by
  have hExp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 1 (by norm_num)).const_mul (2*C+1)
  have hT : Tendsto (fun u : ℝ=>(2*C+1)*(u^(6:ℝ)*Real.exp (-u))) atTop (𝓝 0) := by
    simpa only [mul_zero,neg_mul,one_mul] using hExp
  filter_upwards [hT.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop (1:ℝ)] with u hExp hu
  dsimp only
  intro f W A hA hF hW hDy
  let N := ⌊Real.exp u⌋₊
  let x := Real.exp u
  let y := x/u^4
  let T := ⌈y⌉₊
  have hu₀ : 0<u := by linarith
  have hx₀ : 0<x := Real.exp_pos _
  have hy₀ : 0<y := by unfold y; positivity
  have hPow₁ : (2*C+1)*u^6≤x := by
    change (2*C+1)*(u^(6:ℝ)*Real.exp (-u))<1 at hExp
    have he : u^(6:ℝ)=u^6 := by exact Real.rpow_natCast u 6
    rw [he,Real.exp_neg] at hExp
    unfold x
    have h := (mul_lt_mul_right (Real.exp_pos u)).mpr hExp
    field_simp [(Real.exp_pos u).ne'] at h
    linarith
  have hPow : (2*C+1)*u^2≤y := by
    apply (le_div_iff₀ (show 0<u^4 by positivity)).mpr
    calc
      _ = (2*C+1)*u^6 := by ring
      _ ≤ _ := hPow₁
  have hy : 1≤y := by
    have hU := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hu 2
    have h' := mul_le_mul (show (1:ℝ)≤2*C+1 by linarith) hU (by norm_num) (by linarith)
    simpa using h'.trans hPow
  have hTup : (T:ℝ)<y+1 := Nat.ceil_lt_add_one hy₀.le
  have hNup : (N:ℝ)≤x := Nat.floor_le hx₀.le
  have hOne : 1≤u^d := Real.one_le_rpow hu hd
  have hSmall (n : ℕ) (hn : n≤N) (hnT : n/2<T) :
      ‖(∑ p∈Finset.Icc 1 n,f p)-(n:ℂ)*W‖≤8*C*x := by
    have hnU : (n:ℝ)≤4*y := by
      have hh : n≤2*T := by omega
      have hR : (n:ℝ)≤2*(T:ℝ) := by exact_mod_cast hh
      linarith
    have hS : (∑ p∈Finset.Icc 1 n,‖f p‖)≤(n:ℝ)*(C*u^2) := by
      calc
        _ ≤ ∑ _p∈Finset.Icc 1 n,C*u^2 := Finset.sum_le_sum
          (fun p hp=>hF p ((Finset.mem_Icc.mp hp).2.trans hn))
        _ = _ := by simp [nsmul_eq_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (n:ℝ)*(C*u^2)+(n:ℝ)*(C*u^2) :=
        add_le_add ((norm_sum_le _ _).trans hS) (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
      _ ≤ (4*y)*(C*u^2)+(4*y)*(C*u^2) :=
        add_le_add (mul_le_mul_of_nonneg_right hnU (by positivity))
          (mul_le_mul_of_nonneg_right hnU (by positivity))
      _ = (8*C*x)/u^2 := by unfold y; field_simp [hu₀.ne']; ring
      _ ≤ _ := div_le_self (by positivity) (by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hu 2)
  have hOdd (n : ℕ) (hn : n≤N) (hnT : T≤n/2) (hnO : n≠2*(n/2)) :
      ‖f n-W‖≤((n/2:ℕ):ℝ)*u^d := by
    calc
      _ ≤ C*u^2+C*u^2 := (norm_sub_le _ _).trans (add_le_add (hF n hn) hW)
      _ ≤ y := by nlinarith only [hPow,sq_nonneg u]
      _ ≤ ((n/2:ℕ):ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnT)
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hOne
  have H := pratt_label_complex_dyadic_half_cumulative f N T W (8*C*x) (A*u^d) (u^d)
    (by positivity) (by positivity) (by positivity) hSmall hDy hOdd
  let V := (∑ p∈Finset.Icc 1 N,f p)-(N:ℂ)*W
  have hInv : Real.exp (-u)*x=1 := by unfold x; rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have he : (Real.exp (-u):ℂ)*(∑ p∈Finset.Icc 1 N,f p)-W=
      (Real.exp (-u):ℂ)*V+Complex.ofReal (Real.exp (-u)*((N:ℝ)-x))*W := by
    unfold V
    push_cast
    have hh : (Real.exp (-u):ℂ)*(x:ℂ)=1 := by exact_mod_cast hInv
    simp only [Complex.ofReal_exp,Complex.ofReal_neg] at hh ⊢
    linear_combination W*hh
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hE₁ : ‖(Real.exp (-u):ℂ)*V‖≤(A+1)*u^d+8*C := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    have h := mul_le_mul_of_nonneg_left H (Real.exp_pos (-u)).le
    refine h.trans ?_
    have he : Real.exp (-u)*(N:ℝ)≤1 :=
      (mul_le_mul_of_nonneg_left hNup (Real.exp_pos (-u)).le).trans_eq hInv
    calc
      _ = (Real.exp (-u)*(N:ℝ))*((A+1)*u^d)+8*C*(Real.exp (-u)*x) := by ring
      _ ≤ _ := by rw [hInv,mul_one]; simpa only [one_mul] using
        add_le_add_right (mul_le_mul_of_nonneg_right he (by positivity : 0≤(A+1)*u^d)) (8*C)
  have hE₂ : ‖Complex.ofReal (Real.exp (-u)*((N:ℝ)-x))*W‖≤C := by
    have hNlo : x<(N:ℝ)+1 := Nat.lt_floor_add_one _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonpos (by linarith)]
    have hR : -(↑N-x)≤1 := by linarith
    have hRP : 0≤-(↑N-x) := by linarith
    have hU₂ : u^2≤x := by
      have hh : u^2≤u^6 := by
        have z := Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (2:ℝ)≤6)
        rw [show u^(2:ℝ)=u^2 by exact Real.rpow_natCast u 2,
          show u^(6:ℝ)=u^6 by exact Real.rpow_natCast u 6] at z
        exact z
      exact hh.trans ((le_mul_of_one_le_left (by positivity) (show 1≤2*C+1 by linarith)).trans hPow₁)
    calc
      _ ≤ (Real.exp (-u)*1)*(C*u^2) := mul_le_mul
        (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le) hW (norm_nonneg _) (by positivity)
      _ ≤ (Real.exp (-u)*1)*(C*x) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hU₂ hC) (by positivity)
      _ = _ := by
        calc
          _ = C*(Real.exp (-u)*x) := by ring
          _ = _ := by rw [hInv,mul_one]
  refine (add_le_add hE₁ hE₂).trans ?_
  have H := le_mul_of_one_le_right (show 0≤9*C by positivity) hOne
  nlinarith only [H]

#print axioms pratt_label_complex_dyadic_log_scaled
end
end Pratt
