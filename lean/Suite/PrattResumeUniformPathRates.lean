import Suite.PrattResumeMultiplierScaleBounds
import Suite.PrattResumePairHarmonic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1250000

theorem prattScale_ratio (i j : ℕ) (h : j ≤ i) :
    prattScale j/prattScale i=((1:ℝ)/2)^(i-j) := by
  unfold prattScale
  have ha : 0<Real.log 2 := Real.log_pos (by norm_num)
  have HA : i=j+(i-j) := by omega
  conv_lhs => rw [HA, pow_add]
  rw [div_pow,one_pow]
  field_simp [ha.ne',show (2:ℝ)^j≠0 by positivity,show (2:ℝ)^(i-j)≠0 by positivity]
  <;> ring

/-- The full indexed one/pair weighted path rates follow from the
    fixed-second-multiplier sieve, also including small index bands and
    both descending and nondecreasing cases. -/
theorem pratt_uniform_path_rates
    (OK : ℕ→Prop) [DecidablePred OK] (G : ℕ→Prop) [DecidablePred G]
    (r : ℕ→ℝ) (A F τ : ℝ) (hA : 0≤A) (hF : 1≤F) (hτ : 0≤τ) (hτ₂ : τ≤2)
    (hr : ∀ i,OK i→0<r i ∧ prattScale i≤F*r i)
    (hFixed : ∀ i n h, 12 ≤ i → OK i → G n →
      (∑ m∈(prattMultiplierIndex i).filter
        (fun m=>G (m*n+1) ∧ (h=0 ∨ G (h*(m*n+1)+1))),1/(m:ℝ))≤
        A*prattScale i*(if h=0 then 1/r i else ((h:ℝ)/(h.totient:ℝ))/(r i)^2)) :
    let B (i : ℕ) := if OK i then prattMultiplierIndex i else ∅
    ∃ C : ℝ, 0<C ∧
      (∀ i n,G n→(∑ m∈(B i).filter (fun m=>G (m*n+1)),τ/(m:ℝ))≤C) ∧
      (∀ i j n,G n→
        (∑ m∈(B i).filter (fun m=>G (m*n+1)),
          (τ/(m:ℝ))*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),τ/(h:ℝ))) ≤
          C^2*((1:ℝ)/2)^(i-j)) := by
  classical
  let B (i : ℕ) := if OK i then prattMultiplierIndex i else ∅
  let C₁ := 1+2*A*F+32768*Real.exp 1
  let C₂ := 4096*C₁^2+16*A*Real.exp 1*F^2
  let C := C₁+C₂+1
  have hFp : 0≤F := zero_le_one.trans hF
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hC₂ : 0≤C₂ := by unfold C₂; positivity
  have hCp : 0<C := by unfold C; positivity
  have hC₁C : C₁≤C := by unfold C; linarith only [hC₂]
  have hC₁sq : C₁^2≤C^2 := pow_le_pow_left₀ hC₁ hC₁C _
  have hC₂sq : C₂≤C^2 := by unfold C; nlinarith [sq_nonneg (C₁+C₂)]
  have hBM (i m : ℕ) (hm : m∈B i) : 0<m ∧ Real.log (m:ℝ)<2*prattScale i := by
    have H : B i⊆prattMultiplierIndex i := by unfold B; split <;> simp
    have HH := prattMultiplierIndex_log_range i m (H hm)
    exact ⟨HH.1,HH.2.2⟩
  have hVsmall (i : ℕ) (hi : i<12) : prattScale i≤4096*Real.log 2 := by
    unfold prattScale
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi.le).trans_eq (by norm_num))
      (Real.log_nonneg (by norm_num))
  have hAstep (i n : ℕ) (hn : G n) :
      (∑ m∈(B i).filter (fun m=>G (m*n+1)),τ/(m:ℝ))≤C₁ := by
    rw [show (∑ m∈(B i).filter (fun m=>G (m*n+1)),τ/(m:ℝ))=
        τ*∑ m∈(B i).filter (fun m=>G (m*n+1)),1/(m:ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)]
    by_cases hi : 12 ≤ i
    · by_cases hOK : OK i
      · have HH := hFixed i n 0 hi hOK hn
        simp only [true_or,and_true,if_true] at HH
        have hR := hr i hOK
        have H := mul_le_mul_of_nonneg_left HH hτ
        unfold B
        rw [if_pos hOK]
        refine H.trans ?_
        have HX : prattScale i/r i≤F := (div_le_iff₀ hR.1).mpr hR.2
        have HY : τ*(A*prattScale i*(1/r i))≤2*A*F := by
          have HZ := mul_le_mul hτ₂ HX (div_nonneg (prattScale_pos _).le hR.1.le) (by norm_num)
          have HT := mul_le_mul_of_nonneg_left HZ hA
          convert HT using 1 <;> ring
        exact HY.trans (by unfold C₁; linarith [Real.exp_pos 1])
      · simp [B,hOK,hC₁]
    · have hBound : (∑ m ∈ (B i).filter (fun m=>G (m*n+1)),1/(m:ℝ))≤
        (4*Real.exp 1)*prattScale i := by
        calc
          _ ≤ ∑ m ∈ (B i).filter (fun m=>G (m*n+1)),1/(m.totient:ℝ) := by
            apply Finset.sum_le_sum
            intro m hm
            have hp := (hBM i m (Finset.mem_filter.mp hm).1).1
            exact div_le_div_of_nonneg_left zero_le_one
              (by exact_mod_cast Nat.totient_pos.mpr hp) (by exact_mod_cast Nat.totient_le m)
          _ ≤ _ := pratt_totient_scale _ _ (prattScale_half_le i)
            (fun m hm=>hBM i m (Finset.mem_filter.mp hm).1)
      have H := mul_le_mul_of_nonneg_left hBound hτ
      refine H.trans ?_
      have H₀ := (hVsmall i (lt_of_not_ge hi)).trans
        (show 4096*Real.log 2≤4096 by
          have H := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
          linarith)
      have H₁ := mul_le_mul_of_nonneg_left H₀ (show 0≤4*Real.exp 1 by positivity)
      have H₂ := mul_le_mul hτ₂ H₁ (show 0≤(4*Real.exp 1)*prattScale i by
        exact mul_nonneg (by positivity) (prattScale_pos _).le) (by norm_num)
      unfold C₁
      nlinarith only [H₂,show 0≤2*A*F by positivity]
  refine ⟨C,hCp,fun i n hn=>(hAstep i n hn).trans hC₁C,?_⟩
  intro i j n hn
  let s := ∑ m∈(B i).filter (fun m=>G (m*n+1)),
    (τ/(m:ℝ))*(∑ h∈(B j).filter (fun h=>G (h*(m*n+1)+1)),τ/(h:ℝ))
  have hU : s≤C₁^2 := by
    unfold s
    calc
      _ ≤ ∑ m∈(B i).filter (fun m=>G (m*n+1)),(τ/(m:ℝ))*C₁ :=
        Finset.sum_le_sum (fun m hm=>mul_le_mul_of_nonneg_left
          (hAstep j (m*n+1) (Finset.mem_filter.mp hm).2) (by positivity))
      _ ≤ _ := by
        rw [←Finset.sum_mul,pow_two]
        exact mul_le_mul_of_nonneg_right (hAstep i n hn) hC₁
  change s≤C^2*((1:ℝ)/2)^(i-j)
  by_cases hij : j ≤ i
  · rw [←prattScale_ratio i j hij]
    have hRat : 0≤prattScale j/prattScale i := div_nonneg (prattScale_pos _).le (prattScale_pos _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC₂sq hRat)
    by_cases hi : 12 ≤ i
    · by_cases hOK : OK i
      · have Hr := hr i hOK
        have Hpair := pratt_pair_harmonic_from_fixed_second (B i) (B j) G n τ (prattScale j)
          (A*prattScale i/(r i)^2) hτ (prattScale_half_le j)
          (div_nonneg (mul_nonneg hA (prattScale_pos _).le) (sq_nonneg _)) (hBM j) (by
            intro h hh
            have hp := (hBM j h hh).1
            have HF := hFixed i n h hi hOK hn
            simp only [hp.ne',false_or,if_false] at HF
            unfold B
            rw [if_pos hOK]
            exact HF.trans_eq (by ring))
        have Hnumerator :
            (A*prattScale i/(r i)^2)≤(A*F^2)/(prattScale i) := by
          have H₀ := pow_le_pow_left₀ (prattScale_pos _).le Hr.2 2
          rw [mul_pow] at H₀
          apply (div_le_div_iff₀ (sq_pos_of_pos Hr.1) (prattScale_pos i)).mpr
          nlinarith [mul_le_mul_of_nonneg_left H₀ hA]
        have hτsquare : τ^2≤4 := by nlinarith
        have H' : s≤16*A*Real.exp 1*F^2*(prattScale j/prattScale i) := by
          refine Hpair.trans ?_
          have HH := mul_le_mul hτsquare Hnumerator
            (div_nonneg (mul_nonneg hA (prattScale_pos _).le) (sq_nonneg _)) (by norm_num)
          have HC := mul_le_mul_of_nonneg_right HH
            (show 0≤(4*Real.exp 1)*prattScale j from mul_nonneg (by positivity) (prattScale_pos _).le)
          convert HC using 1 <;> ring
        exact H'.trans (mul_le_mul_of_nonneg_right (by unfold C₂; linarith [sq_nonneg C₁]) hRat)
      · have hZero : s=0 := by unfold s B; simp [hOK]
        rw [hZero]
        exact mul_nonneg hC₂ hRat
    · have Hratio : 1/4096≤prattScale j/prattScale i := by
        have HP₁ : Real.log 2≤prattScale j := by
          unfold prattScale
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : 1≤(2:ℝ)^j)
            (Real.log_nonneg (by norm_num))
        have HP₂ := hVsmall i (lt_of_not_ge hi)
        apply (le_div_iff₀ (prattScale_pos _)).mpr
        linarith only [HP₁,HP₂]
      have H' := mul_le_mul_of_nonneg_left Hratio
        (show 0≤(4096:ℝ)*C₁^2 by positivity)
      have HE : (4096*C₁^2)*(1/4096:ℝ)=C₁^2 := by ring
      rw [HE] at H'
      exact hU.trans (H'.trans (mul_le_mul_of_nonneg_right (by unfold C₂; apply le_add_of_nonneg_right; positivity) hRat))
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hij),pow_zero,mul_one]
    exact hU.trans hC₁sq

#print axioms prattScale_ratio
#print axioms pratt_uniform_path_rates
end
end Pratt
