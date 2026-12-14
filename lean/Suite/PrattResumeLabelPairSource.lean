import Suite.PrattResumeLabelPairDyadicSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Uniform in the multiplier, the original two-form prime count
from the manuscript's equation (pairs). -/
theorem pratt_labels_prime_pairs_source :
    ∃ K : ℝ,0<K ∧ ∀ R b : ℕ,3≤R → 0<b →
      ((prattLabelPrimePairDyad b R).card:ℝ)≤
        K*((R:ℝ)/(Real.log (R:ℝ))^2)*((b:ℝ)/(b.totient:ℝ)) := by
  have H₀ := (isLittleO_log_rpow_atTop (r:=1/4) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  have H₁ (r : ℝ) (hr : (2:ℝ)^16≤r) : 2≤r^(1/16:ℝ) := by
    have H := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^16) hr (by norm_num : 0≤(1/16:ℝ))
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at H
    norm_num at H
    exact H
  have H : ∀ᶠ R : ℕ in atTop,
      Real.log (R:ℝ)≤(R:ℝ)^(1/4:ℝ) ∧ 2≤(R:ℝ)^(1/16:ℝ) := by
    have Hnat := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H₀
    filter_upwards [Hnat,eventually_ge_atTop (2^16:ℕ)] with R HR hR
    have hR' : (2:ℝ)^16≤R := by exact_mod_cast hR
    have hR₁ : 1≤(R:ℝ) := (by norm_num : (1:ℝ)≤2^16).trans hR'
    have hR₂ : (0:ℝ)≤R := by positivity
    change ‖Real.log (R:ℝ)‖≤1*‖(R:ℝ)^(1/4:ℝ)‖ at HR
    rw [Real.norm_of_nonneg (Real.log_nonneg hR₁),Real.norm_of_nonneg (Real.rpow_nonneg hR₂ _),one_mul] at HR
    exact ⟨HR,H₁ _ hR'⟩
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp H
  let K₁ := prattLabelGeometricSieveConstant*128^2+4
  let K₂ := (Real.log (R₀:ℝ))^2
  have hK₁ : 0<K₁ := by unfold K₁ prattLabelGeometricSieveConstant; positivity
  have hK₂ : 0≤K₂ := sq_nonneg _
  refine ⟨K₁+K₂,by linarith,?_⟩
  intro R b hR hb
  let r : ℝ := R
  let L := Real.log r
  let z := r^(1/16:ℝ)
  let β := (b:ℝ)/(b.totient:ℝ)
  have hr₁ : 1<r := by dsimp [r]; exact_mod_cast (show 1<R by omega)
  have hr₀ : 0<r := by linarith only [hr₁]
  have hL : 0<L := Real.log_pos hr₁
  have hβ : 1≤β := by
    have hp : 0<(b.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hb)
    exact (le_div_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast Nat.totient_le b)
  have hTerm : 0≤r/L^2*β := by
    have := le_trans zero_le_one hβ
    positivity
  change ((prattLabelPrimePairDyad b R).card:ℝ)≤(K₁+K₂)*(r/L^2)*β
  by_cases hcut : R₀≤R
  · obtain ⟨hlog,hz⟩:=hR₀ R hcut
    have hzR : z≤r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr₁.le
        (by norm_num : (1/16:ℝ)≤1)
    have hS := pratt_label_pair_dyadic_sieve b R z hb hz hzR
    have hLg : Real.log z=L/16 := by unfold z L; rw [Real.log_rpow hr₀]; ring
    have hPow : z^4=r^(1/4:ℝ) := by
      unfold z
      rw [←Real.rpow_natCast,←Real.rpow_mul hr₀.le]
      norm_num
    have hSq : (r^(1/4:ℝ))^2=r^(1/2:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hr₀.le]
      norm_num
    have hRSq : (r^(1/2:ℝ))^2=r := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hr₀.le]
      norm_num
    have hC : ((⌈z^4⌉₊:ℕ):ℝ)^2≤4*r^(1/2:ℝ) := by
      have hZ : 1≤z^4 := one_le_pow₀ (by linarith : 1≤z)
      have HC := (Nat.ceil_lt_add_one (show 0≤z^4 by positivity)).le
      have HD : ((⌈z^4⌉₊:ℕ):ℝ)≤2*(z^4) := by linarith only [hZ,HC]
      have HH := pow_le_pow_left₀ (Nat.cast_nonneg _) HD 2
      rw [mul_pow,hPow,hSq] at HH
      norm_num at HH
      rwa [hPow]
    have hSqrt : r^(1/2:ℝ)≤r/L^2 := by
      have HH := pow_le_pow_left₀ hL.le hlog 2
      rw [hSq] at HH
      apply (le_div_iff₀ (by positivity : 0<L^2)).mpr
      exact (mul_le_mul_of_nonneg_left HH (Real.rpow_nonneg hr₀.le _)).trans_eq
        (by rw [←pow_two,hRSq])
    have hCe : ((⌈z^4⌉₊:ℕ):ℝ)^2≤4*(r/L^2)*β :=
      (hC.trans (mul_le_mul_of_nonneg_left hSqrt (by norm_num))).trans
        (le_mul_of_one_le_right (by positivity) hβ)
    have hMain : r*prattLabelGeometricSieveConstant*(8/Real.log z)^2*β =
        (prattLabelGeometricSieveConstant*128^2)*(r/L^2)*β := by
      rw [hLg]
      field_simp [hL.ne'] <;> ring_nf <;> simp
    change _≤r*prattLabelGeometricSieveConstant*(8/Real.log z)^2*β+
      ((⌈z^4⌉₊:ℕ):ℝ)^2 at hS
    refine hS.trans ?_
    rw [hMain]
    calc
      _ ≤ (prattLabelGeometricSieveConstant*128^2)*(r/L^2)*β+4*(r/L^2)*β := add_le_add_left hCe _
      _ = K₁*(r/L^2*β) := by unfold K₁; ring
      _ ≤ (K₁+K₂)*(r/L^2*β) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₂) hTerm
      _ = _ := by ring
  · have hRN : R≤R₀ := by omega
    have hBig : 0<Real.log (R₀:ℝ) := hL.trans_le
      (Real.log_le_log hr₀ (by dsimp [r]; exact_mod_cast hRN))
    have hLsq : L^2≤K₂ := pow_le_pow_left₀ hL.le (show L≤Real.log (R₀:ℝ) from Real.log_le_log hr₀ (by dsimp [r]; exact_mod_cast hRN)) 2
    have hCard : ((prattLabelPrimePairDyad b R).card:ℝ)≤r := by
      have HH := Finset.card_filter_le (s:=Finset.Icc (R+1) (2*R))
        (fun r=>r.Prime ∧ (b*r+1).Prime)
      rw [Nat.card_Icc] at HH
      dsimp [r]
      exact_mod_cast (show (prattLabelPrimePairDyad b R).card≤R by unfold prattLabelPrimePairDyad; omega)
    refine hCard.trans ?_
    calc
      r = L^2*(r/L^2) := by field_simp [hL.ne']
      _ ≤ K₂*(r/L^2) := mul_le_mul_of_nonneg_right hLsq (by positivity)
      _ ≤ K₂*(r/L^2)*β := le_mul_of_one_le_right (by positivity) hβ
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)

#print axioms pratt_labels_prime_pairs_source
end
end Pratt
