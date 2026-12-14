import Suite.PrattResumeLongLinkWeight
import Suite.PrattResumeTinyRetainedStrong

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

def prattTiltedWord (σ : ℕ) (τ : ℝ) (q : ℕ) (w : List ℕ) : ℝ :=
  τ^w.length*prattLogWeight σ (readPrimePath q w)/prattLogWeight σ q

theorem pratt_log_weight_pos (σ q : ℕ) (hq : 1<q) : 0<prattLogWeight σ q := by
  have hL : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hQ : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  unfold prattLogWeight
  positivity

theorem pratt_tilted_word_mul (σ : ℕ) (τ : ℝ) (q : ℕ) (w v : List ℕ)
    (hp : 1<readPrimePath q w) :
    prattTiltedWord σ τ q (w++v)=
      prattTiltedWord σ τ q w*prattTiltedWord σ τ (readPrimePath q w) v := by
  have HH := (pratt_log_weight_pos σ _ hp).ne'
  unfold prattTiltedWord
  rw [readPrimePath_append,List.length_append,pow_add]
  by_cases HQ : prattLogWeight σ q=0
  · simp [HQ]
  · field_simp [HH,HQ] <;> ring

theorem pratt_tilted_word_le_tiny (σ : ℕ) (τ : ℝ) (q : ℕ) (w : List ℕ) (hτ : 0≤τ)
    (hq : 1<q) (hp : q≤readPrimePath q w) :
    prattTiltedWord σ τ q w≤prattTinyWeight τ q w := by
  let p := readPrimePath q w
  have hqr : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hpr : 0<(p:ℝ) := by exact_mod_cast (show 0<p from (show 0<q by omega).trans_le hp)
  have hℓq := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq)
  have hℓp := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hq.trans_le hp)
  have hℓ := Real.log_le_log hqr (show (q:ℝ)≤p by exact_mod_cast hp)
  have HH : (Real.log (q:ℝ))^σ≤(Real.log (p:ℝ))^σ := pow_le_pow_left₀ hℓq.le hℓ _
  calc
    _ = prattTinyWeight τ q w * ((Real.log (q:ℝ))^σ/(Real.log (p:ℝ))^σ) := by
      unfold prattTiltedWord prattTinyWeight prattLogWeight
      change _ = _ * ((Real.log (q:ℝ))^σ/(Real.log (p:ℝ))^σ)
      change τ^w.length*(1/((p:ℝ)*(Real.log (p:ℝ))^σ))/(1/((q:ℝ)*(Real.log (q:ℝ))^σ)) =
        τ^w.length*(q:ℝ)/(p:ℝ)*((Real.log (q:ℝ))^σ/(Real.log (p:ℝ))^σ)
      field_simp [hqr.ne',hpr.ne',hℓq.ne',hℓp.ne'] <;> ring
    _ ≤ _ := mul_le_of_le_one_right (by unfold prattTinyWeight; positivity) ((div_le_one (by positivity)).mpr HH)

theorem pratt_tilted_one_le_harmonic (σ q m : ℕ) (hq : 1<q) (hm : 2≤m) :
    prattLogWeight σ (m*q+1)/prattLogWeight σ q≤1/(m:ℝ) := by
  have h := pratt_tilted_word_le_tiny σ 1 q [m] (by norm_num) hq
    (by have H := Nat.le_mul_of_pos_left q (by omega : 0<m); simp [readPrimePath] at *; omega)
  have HH := primePath_harmonic_weight [m] q (show 0<q by omega)
    (fun a ha=>by simp at ha; simpa [ha] using hm) 1 (by norm_num)
  simp [prattTiltedWord,prattTinyWeight,readPrimePath] at h HH
  exact h.trans (by simpa only [one_div] using HH)

#print axioms pratt_tilted_word_le_tiny
#print axioms pratt_tilted_word_mul
#print axioms pratt_tilted_one_le_harmonic
end
end Pratt
