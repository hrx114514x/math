import Suite.FKSSamplingIterationPolynomial
import Suite.FKSSamplingExplicitBitCap

namespace FKS
set_option maxHeartbeats 2200000
def samplingExplicitFuelRatio (n : ℕ) : ℚ :=
  (16*(n:ℚ)/(samplingGammaRat n)^2)/((samplingKappaRat n)^2/(2*(n:ℚ)^2))

def samplingExplicitFuel (n : ℕ) : ℕ := ⌈samplingExplicitFuelRatio n⌉₊

/-- The actual executable rational ceiling simultaneously satisfies
the analytic log stopping threshold and a fixed polynomial budget. -/
theorem sampling_explicit_fuel_polynomial :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧ ∀ n : ℕ,2 ≤ n → (samplingExplicitFuel n:ℝ) ≤ C*(n:ℝ)^K ∧
      Real.log (16*(n:ℝ)/(samplingGammaRat n:ℝ)^2) ≤ 
        (samplingExplicitFuel n:ℝ)*((samplingKappaRat n:ℝ)^2/(2*(n:ℝ)^2)) := by
  let k := samplingProgressExponent
  let z := (samplingProgressScaleRat:ℝ)
  let c₁ := z/8
  let c₂ := z/2
  have hz : 0<z := by
    change 0<(samplingProgressScaleRat:ℝ)
    exact_mod_cast sampling_progress_scale_rat_pos
  have h₁ : 0<c₁ := by dsimp [c₁]; positivity
  have h₂ : 0<c₂ := by dsimp [c₂]; positivity
  let C₀ := (32:ℝ)/(c₁^2*c₂^2)
  let K := (k+1)*2+k*2+3
  have hC₀ : 0<C₀ := by dsimp [C₀]; positivity
  refine ⟨K,C₀+1,by linarith only [hC₀],?_⟩
  intro n hn
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := by linarith only [hn₂]
  let Γ := (samplingGammaRat n:ℝ)
  let κ := (samplingKappaRat n:ℝ)
  let a := (16:ℝ)*n/Γ^2
  let r := κ^2/(2*(n:ℝ)^2)
  have hScale := sampling_gamma_kappa_exact_real_scale n hn
  have hΓ : Γ=c₁/(n:ℝ)^(k+1) :=
    (eq_div_iff (pow_pos hn₀ _).ne').mpr hScale.1
  have hκ : κ=c₂/(n:ℝ)^k :=
    (eq_div_iff (pow_pos hn₀ _).ne').mpr hScale.2
  have hΓ₀ : 0<Γ := hΓ.symm ▸ div_pos h₁ (pow_pos hn₀ _)
  have hκ₀ : 0<κ := hκ.symm ▸ div_pos h₂ (pow_pos hn₀ _)
  have ha : 0<a := by dsimp [a]; positivity
  have hr : 0<r := by dsimp [r]; positivity
  have hPow : (n:ℝ)^K=((n:ℝ)^(k+1))^2*((n:ℝ)^k)^2*(n:ℝ)^3 := by
    unfold K
    rw [pow_add,pow_add, pow_mul,pow_mul]
  have hX : a/r=C₀*(n:ℝ)^K := by
    unfold a r C₀
    rw [hΓ,hκ,hPow]
    field_simp [ne_of_gt h₁,ne_of_gt h₂,ne_of_gt hn₀] <;> ring
  let Q := samplingExplicitFuelRatio n
  let N := samplingExplicitFuel n
  have hQ : (Q:ℝ)=a/r := by
    unfold Q samplingExplicitFuelRatio
    push_cast
    rfl
  have hQpos : 0≤Q := by
    have H : 0≤(Q:ℝ) := by rw [hQ]; positivity
    exact_mod_cast H
  have hN : a/r ≤ (N:ℝ) := by
    rw [← hQ]
    exact_mod_cast (Nat.le_ceil Q)
  have hN' : (N:ℝ)<a/r+1 := by
    rw [← hQ]
    have H : (N:ℝ)<((Q+1:ℚ):ℝ) := by exact_mod_cast (Nat.ceil_lt_add_one hQpos)
    push_cast at H
    exact H
  have hPow₁ : (1:ℝ) ≤ (n:ℝ)^K := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ n by linarith only [hn₂]) K
  refine ⟨?_ ,?_⟩
  · rw [hX] at hN'
    linarith only [hN',hPow₁]
  · change Real.log a ≤ (N:ℝ)*r
    have H := (div_le_iff₀ hr).mp hN
    have H' := Real.log_le_sub_one_of_pos ha
    linarith only [H,H']

#print axioms sampling_explicit_fuel_polynomial
end FKS
