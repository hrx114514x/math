import Suite.PrattResumeLabelPairSource
import Suite.PrattResumeLabelPairWindow
import Suite.PrattResumeLabelLargeTransport
import Mathlib.Data.Nat.Totient
import Suite.PrattResumeLabelCenteredBaseMoment
import Suite.PrattResumeLabelLargeScale
import Suite.PrattResumeTotientHarmonic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- The two-form sieve row needed for the genuine large-product boundary
off-diagonal, including absorption of the two integer endpoints. -/
theorem pratt_label_offdiag_affine_row :
    ∃ A : ℝ,0<A ∧ ∀ (X b : ℕ),0<X → 0<b →
      let U := Real.log (X:ℝ)
      36≤U → (b:ℝ)≤2*Real.exp (2*U/3) → 2*U^2≤Real.exp (U/3) →
      ((prattLabelAffinePairWindow X b).card:ℝ)≤
        A*(X:ℝ)/U^2*(1/(b.totient:ℝ)) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_prime_pairs_source
  refine ⟨16*K+2,by positivity,?_⟩
  intro X b hX hb
  dsimp only
  intro hU hB hE
  let U := Real.log (X:ℝ)
  let R := X/b
  let l := Real.log (R:ℝ)
  have hU₀ : 0<U := by unfold U; linarith
  have hb₀ : (0:ℝ)<b := by exact_mod_cast hb
  have hX₀ : (0:ℝ)<X := by exact_mod_cast hX
  have hExp : Real.exp U=(X:ℝ) := Real.exp_log hX₀
  have hInv : Real.exp (U/3)/2≤(X:ℝ)/(b:ℝ) := by
    apply (le_div_iff₀ hb₀).mpr
    calc
      _ ≤ (Real.exp (U/3)/2)*(2*Real.exp (2*U/3)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by
        rw [show Real.exp (U/3)/2*(2*Real.exp (2*U/3))=Real.exp (U/3)*Real.exp (2*U/3) by ring,
          ←Real.exp_add,show U/3+2*U/3=U by ring,hExp]
  have hRF : (X:ℝ)/(b:ℝ)<(R:ℝ)+1 := by
    apply (div_lt_iff₀ hb₀).mpr
    have H : X<(R+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    exact_mod_cast H
  have hExp₄ : (12:ℝ)≤Real.exp (U/3) := by
    change 36≤U at hU
    linarith [Real.add_one_le_exp (U/3)]
  have hRL : Real.exp (U/3)/4≤(R:ℝ) := by linarith
  have hr₃ : 3≤R := by exact_mod_cast (show (3:ℝ)≤R by linarith)
  have hr₀ : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hLog : U/4≤l := by
    have H := Real.log_le_log (by positivity : 0<Real.exp (U/3)/4) hRL
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (4:ℝ)≠0),Real.log_exp] at H
    have H₁ : Real.log 4≤3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    change 36≤U at hU
    unfold l
    linarith
  have hLog₀ : 0<l := by linarith
  have hR : (R:ℝ)≤(X:ℝ)/(b:ℝ) := (le_div_iff₀ hb₀).mpr
    (by exact_mod_cast Nat.div_mul_le_self X b)
  have hBt : (0:ℝ)<b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hCount : ((prattLabelAffinePairWindow X b).card:ℝ)≤
      ((prattLabelPrimePairDyad b R).card:ℝ)+2 := by
    exact_mod_cast pratt_label_pair_window_count X b hb
  have hKRate : K*((R:ℝ)/l^2)*((b:ℝ)/(b.totient:ℝ)) ≤
      (16*K)*(X:ℝ)/U^2*(1/(b.totient:ℝ)) := by
    have HH : (R:ℝ)/l^2≤((X:ℝ)/(b:ℝ))/(U/4)^2 :=
      (div_le_div_of_nonneg_left hr₀.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hLog 2)).trans
      (div_le_div_of_nonneg_right hR (sq_nonneg _))
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HH hK.le)
      (div_nonneg hb₀.le hBt.le)
    calc
      _ = K*((R:ℝ)/l^2)*((b:ℝ)/(b.totient:ℝ)) := by ring
      _ ≤ _ := H
      _ = _ := by field_simp [hU₀.ne',hBt.ne',hb₀.ne']; ring
  have hφb : (b.totient:ℝ)≤b := by exact_mod_cast Nat.totient_le b
  have hErr : 1≤(X:ℝ)/U^2*(1/(b.totient:ℝ)) := by
    rw [mul_one_div]
    apply (le_div_iff₀ hBt).mpr
    rw [one_mul]
    apply (le_div_iff₀ (sq_pos_of_pos hU₀)).mpr
    calc
      _ ≤ (b:ℝ)*U^2 := mul_le_mul_of_nonneg_right hφb (sq_nonneg _)
      _ ≤ (2*Real.exp (2*U/3))*U^2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
      _ = (2*U^2)*Real.exp (2*U/3) := by ring
      _ ≤ Real.exp (U/3)*Real.exp (2*U/3) := mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add,show U/3+2*U/3=U by ring,hExp]
  have H := hCount.trans (add_le_add_right ((HK R b hr₃ hb).trans hKRate) _)
  have hTwo : (2:ℝ)≤2*((X:ℝ)/U^2*(1/(b.totient:ℝ))) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hErr (by norm_num : (0:ℝ)≤2)
  exact H.trans ((add_le_add_left hTwo ((16*K)*(X:ℝ)/U^2*(1/(b.totient:ℝ)))).trans_eq (by ring))

#print axioms pratt_label_offdiag_affine_row
end
end Pratt
