import Suite.PrattResumeFinitePrimeWords
import Suite.PrattResumeTiltedWords
import Suite.PrattResumeHeightEndpointNumeric

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000

def prattFiniteGoodPrimeWords (M q : ℕ) (G : ℕ→Prop) : Finset (List ℕ) := by
  classical
  exact (prattFinitePrimeWords M q).filter (prattGoodPath G q)

def prattFiniteGoodPrimeEndpoints (M q : ℕ) (G : ℕ→Prop) : Finset ℕ :=
  (prattFiniteGoodPrimeWords M q G).image (readPrimePath q)

theorem pratt_finite_good_word_mem {M q : ℕ} {G : ℕ→Prop} {w : List ℕ}
    (g : ∀ p,G p → p.Prime ∧ p≤M) (hw : prattGoodPath G q w) :
    w∈prattFiniteGoodPrimeWords M q G := by
  classical
  have hq := (g q (by simpa using hw.2 0 (by simp))).1.pos
  exact Finset.mem_filter.mpr ⟨pratt_finite_prime_words_mem M q w hq hw.1
    (fun i hi=>(g _ (hw.2 i hi)).1) (g _ (pratt_good_path_end hw)).2,hw⟩

theorem pratt_finite_good_endpoints_mass (σ M q : ℕ) (G : ℕ→Prop) (t : ℝ)
    (ht : 1≤t) (hq : 1<q) (hqM : q≤M)
    (hAll : ∀ W : Finset (List ℕ),(∀ w∈W,prattGoodPath G q w) →
      ∑ w∈W,prattTiltedWord σ t q w≤2*Real.sqrt (Real.log (q:ℝ))) :
    ∑ p∈prattFiniteGoodPrimeEndpoints M q G,prattLogWeight σ p≤
      (2*(Real.log (M:ℝ))^(1/2:ℝ))*prattLogWeight σ q := by
  classical
  let W := prattFiniteGoodPrimeWords M q G
  let w := prattLogWeight σ
  have hW := pratt_log_tilted_mass_nonneg σ
  have hwq : 0<w q := pratt_log_weight_pos σ q hq
  have hqq : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hQQ : (q:ℝ)≤M := by exact_mod_cast hqM
  have HL := Real.log_le_log hqq hQQ
  have HB := hAll W (fun v hv => (Finset.mem_filter.mp hv).2)
  unfold prattTiltedWord at HB
  rw [←Finset.sum_div] at HB
  have HC := (div_le_iff₀ hwq).mp HB
  have hSqrt : Real.sqrt (Real.log (q:ℝ))≤(Real.log (M:ℝ))^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt HL
  change ∑ p∈W.image (readPrimePath q),w p≤_
  calc
    _ ≤ ∑ u∈W,w (readPrimePath q u) :=
      Finset.sum_image_le_of_nonneg (g:=readPrimePath q) (f:=w) (fun p _=>hW p)
    _ ≤ ∑ u∈W,t^u.length*w (readPrimePath q u) := by
      apply Finset.sum_le_sum
      intro u _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ ht : 1≤t^u.length) (hW _)
    _ ≤ 2*Real.sqrt (Real.log (q:ℝ))*w q := HC
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrt (by norm_num)) hwq.le

#print axioms pratt_finite_good_word_mem
#print axioms pratt_finite_good_endpoints_mass
end
end Pratt
