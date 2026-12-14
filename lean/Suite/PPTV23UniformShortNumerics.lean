import Suite.PPTV23UniformizationFactors
import Suite.PPTV23PoissonMoments

namespace LeanSuite.PPTSlot
noncomputable section

theorem sufficiently_small_ordinary_tail (K l : ℕ) (hl : l≤K) (δ : ℝ) (d0 : 0<δ)
    (d1 : δ≤1/(2^(K+3)*(K.factorial:ℝ))) :
    2*δ<1 ∧ (2*δ)^(l+1)/(1-2*δ)≤δ^l/(l.factorial:ℝ) := by
  have pow3 : (8:ℝ)≤2^(K+3) := by
    have p : (2:ℝ)^3≤2^(K+3) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at p ⊢
    exact p
  have f1 : (1:ℝ)≤K.factorial := by exact_mod_cast Nat.factorial_pos K
  have d4 : δ≤1/4 := by
    apply d1.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [mul_le_mul pow3 f1 (by norm_num : 0≤(1:ℝ)) (by positivity : 0≤(2:ℝ)^(K+3))]
  refine ⟨by linarith,?_⟩
  have den : (1:ℝ)/2≤1-2*δ := by linarith
  have hlK : (l.factorial:ℝ)≤K.factorial := by exact_mod_cast Nat.factorial_le hl
  have pp : (2:ℝ)^(l+2)≤2^(K+3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ee : 2^(l+2)*(l.factorial:ℝ)*δ≤1 := by
    have b := (le_div_iff₀ (show 0<(2:ℝ)^(K+3)*(K.factorial:ℝ) by positivity)).mp d1
    have c := mul_le_mul pp hlK (by positivity : 0≤(l.factorial:ℝ)) (by positivity : 0≤(2:ℝ)^(K+3))
    nlinarith [mul_le_mul_of_nonneg_right c d0.le]
  calc
    _ ≤ (2*δ)^(l+1)/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) den
    _ = 2^(l+2)*δ*δ^l := by rw [mul_pow,pow_succ,pow_succ,pow_succ]; ring
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      have z := mul_le_mul_of_nonneg_right ee (pow_nonneg d0.le l)
      convert z using 1 <;> ring

theorem uniform_leaf_single_excursion_factor (H l : ℕ) (hp : 4≤H) (hl : l<2*H) (δ : ℝ) (d0 : 0≤δ) :
    let μ : ℝ := 2/((2*H:ℕ):ℝ)^5
    let c : ℝ := 2*((2*H:ℕ):ℝ)+2*δ
    (14/13:ℝ)^H/(4096*(H:ℝ)^12) ≤
      μ^2*(c-μ)^H*(l.factorial:ℝ)/((H+2+l).factorial:ℝ) := by
  dsimp only
  let μ : ℝ := 2/((2*H:ℕ):ℝ)^5
  let c : ℝ := 2*((2*H:ℕ):ℝ)+2*δ
  let Z : ℝ := ((H+2+l:ℕ):ℝ)
  have Hpos : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have H4 : 4≤(H:ℝ) := by exact_mod_cast hp
  have lH : (l:ℝ)+1≤2*(H:ℝ) := by exact_mod_cast (show l+1≤2*H by omega)
  have z0 : 0<Z := by dsimp [Z]; positivity
  have zD : Z≤(13/4)*(H:ℝ) := by dsimp [Z]; push_cast; linarith
  have μ2 : μ≤2 := by
    dsimp [μ]
    have e : 1≤((2*H:ℕ):ℝ) := by exact_mod_cast (show 1≤2*H by omega)
    have p := one_le_pow₀ e (n:=5)
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have cU : (7/2)*(H:ℝ)≤c-μ := by dsimp [c]; push_cast; linarith
  have h : (14/13:ℝ)*Z≤c-μ := by linarith
  have powH : (14/13:ℝ)^H*Z^H≤(c-μ)^H := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) h _
  have base : (1:ℝ)/(4096*(H:ℝ)^12) * Z^2 ≤ μ^2 := by
    have zz : Z≤4*(H:ℝ) := by linarith
    have p := pow_le_pow_left₀ z0.le zz 2
    calc
      _ ≤ (1:ℝ)/(4096*(H:ℝ)^12) * (4*(H:ℝ))^2 := mul_le_mul_of_nonneg_left p (by positivity)
      _ = _ := by
        dsimp [μ]
        push_cast
        field_simp
        ring
  have fact : ((H+2+l).factorial:ℝ)≤(l.factorial:ℝ)*Z^(H+2) := by
    dsimp [Z]
    have h := factorial_tail_upper l (H+2)
    rw [Nat.add_comm l (H+2)] at h
    exact_mod_cast h
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((14/13:ℝ)^H/(4096*(H:ℝ)^12))*((l.factorial:ℝ)*Z^(H+2)) :=
      mul_le_mul_of_nonneg_left fact (by positivity)
    _ = ((1:ℝ)/(4096*(H:ℝ)^12)*Z^2)*(((14/13:ℝ)^H*Z^H)*(l.factorial:ℝ)) := by
      rw [pow_add]
      ring
    _ ≤ μ^2*((c-μ)^H*(l.factorial:ℝ)) := mul_le_mul base
      (mul_le_mul_of_nonneg_right powH (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

theorem uniform_short_numeric_threshold (B : ℝ) :
    ∃ H₀ : ℕ, ∀ H l : ℕ,H₀≤H → 4≤H → l<2*H → ∀ δ : ℝ,0≤δ →
    let μ : ℝ := 2/((2*H:ℕ):ℝ)^5
    let c : ℝ := 2*((2*H:ℕ):ℝ)+2*δ
    B/(l.factorial:ℝ) < μ^2*(c-μ)^H/((H+2+l).factorial:ℝ) := by
  let z := Real.log (14/13:ℝ)
  have zz : 0<z := Real.log_pos (by norm_num)
  let e := z^13/(4096*(Nat.factorial 13:ℝ))
  have e0 : 0<e := by dsimp [e]; positivity
  obtain ⟨H₀,h₀⟩ := exists_nat_gt (B/e)
  refine ⟨H₀,fun H l hH h4 hl δ d0 => ?_⟩
  have Hr : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hh : B<e*(H:ℝ) := by
    have h : B/e<(H:ℝ) := h₀.trans_le (by exact_mod_cast hH)
    have p := (div_lt_iff₀ e0).1 h
    linarith
  have term : (z*(H:ℝ))^13/(Nat.factorial 13:ℝ)≤Real.exp (z*(H:ℝ)) := by
    rw [real_exp_series]
    exact (NormedSpace.expSeries_div_summable ℝ _).le_tsum _ (fun _ _ => by positivity)
  have expPow : Real.exp (z*(H:ℝ))=(14/13:ℝ)^H := by
    rw [mul_comm,Real.exp_nat_mul,show Real.exp z=(14/13:ℝ) from Real.exp_log (by norm_num)]
  have u : e*(H:ℝ)≤(14/13:ℝ)^H/(4096*(H:ℝ)^12) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ = (z*(H:ℝ))^13/(Nat.factorial 13:ℝ) := by dsimp [e]; ring
      _ ≤ _ := expPow ▸ term
  have full := hh.trans_le (u.trans (uniform_leaf_single_excursion_factor H l h4 hl δ d0))
  dsimp only at full ⊢
  apply (div_lt_iff₀ (by positivity)).2
  convert full using 1 <;> ring

#print axioms uniform_short_numeric_threshold
#print axioms sufficiently_small_ordinary_tail
end
end LeanSuite.PPTSlot
