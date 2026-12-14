import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Pratt
noncomputable section

/-- Original lower-spread side of the exact-depth cone. The shift
x=log u and the actual nonnegative dyad discrepancy e are separated
rather than hidden in a big-O. -/
theorem pratt_seed_lower_spread_cone
    (lo hi τ e x xa xb K j : ℝ)
    (hlo : 0<lo) (hhi : lo<hi)
    (he₀ : 0≤e) (he₁ : e≤1) (hx : xb≤x ∧ x≤xa)
    (hK : 0≤K) (hPlace : K+lo*xa≤0)
    (hClock : K+1≤lo*τ) (hWide : hi*(1-xb)≤(hi-lo)*τ/2)
    (hj₁ : lo*τ≤j) (hj₂ : j≤(lo+hi)*τ/2) :
    1≤j-K ∧ lo*(τ-e+x)≤j-K ∧ j-K≤hi*(τ-e+x) := by
  have hEx := mul_nonneg hlo.le he₀
  have hX := mul_le_mul_of_nonneg_left hx.2 hlo.le
  have hHi : 0<hi := hlo.trans hhi
  have hY : e-x≤1-xb := by linarith only [he₁,hx.1]
  have hN := mul_le_mul_of_nonneg_left hY hHi.le
  exact ⟨by linarith only [hClock,hj₁],by nlinarith only [hj₁,hEx,hX,hPlace],
    by nlinarith only [hj₂,hWide,hN,hK]⟩

/-- Original upper-spread side. This needs the actual strict placement
margin K+hi log b to dominate the dyad logarithm discrepancy. -/
theorem pratt_seed_upper_spread_cone
    (lo hi τ e x xb K j : ℝ)
    (hlo : 0<lo) (hhi : lo<hi) (he : 0≤e)
    (hx : xb≤x ∧ x≤0) (hPlace : hi*e≤K+hi*xb)
    (hClock : K+1≤lo*τ) (hWide : K≤(hi-lo)*τ/2)
    (hj₁ : lo*τ≤j) (hj₂ : (lo+hi)*τ/2≤j) (hj₃ : j≤hi*τ) :
    1≤j-K ∧ lo*(τ-e+x)≤j-K ∧ j-K≤hi*(τ-e+x) := by
  have hHi : 0<hi := hlo.trans hhi
  have H₁ := mul_le_mul_of_nonneg_left hx.1 hHi.le
  have H₂ := mul_nonpos_of_nonneg_of_nonpos hlo.le hx.2
  have H₃ := mul_nonneg hlo.le he
  exact ⟨by linarith only [hClock,hj₁],by nlinarith only [hWide,hj₂,H₂,H₃],
    by nlinarith only [hPlace,hj₃,H₁]⟩

def prattSeedConeClock (Lη t : ℝ) : ℝ := Real.log (Real.log t/Lη)

def prattSeedConeCap (Lδ γ Lη t : ℝ) : ℝ :=
  min 1 (Lδ*Real.exp (γ*prattSeedConeClock Lη t))

/-- Literal source rescaling τ(t_i)=τ(P)+log u_i and D(t_i)≥D(P)u_i^γ. -/
theorem pratt_seed_spread_exact_clock_and_cap (Lη Lδ γ P u : ℝ)
    (hη : 0<Lη) (hδ : 0≤Lδ) (hγ : 0≤γ) (hP : 1<P) (hu : 0<u) (hu1 : u≤1) :
    prattSeedConeClock Lη (P^u)=prattSeedConeClock Lη P+Real.log u ∧
    prattSeedConeCap Lδ γ Lη P*u^γ≤prattSeedConeCap Lδ γ Lη (P^u) := by
  have hP0 : 0<P := zero_lt_one.trans hP
  have hl : 0<Real.log P := Real.log_pos hP
  have he : prattSeedConeClock Lη (P^u)=prattSeedConeClock Lη P+Real.log u := by
    unfold prattSeedConeClock
    rw [Real.log_rpow hP0,mul_div_assoc,Real.log_mul hu.ne' (div_pos hl hη).ne']
    ring
  refine ⟨he,?_⟩
  unfold prattSeedConeCap
  rw [he,mul_add,Real.exp_add,←mul_assoc,mul_comm γ (Real.log u),←Real.rpow_def_of_pos hu]
  have H : u^γ≤1 := by simpa using Real.rpow_le_rpow hu.le hu1 hγ
  have H₀ : 0≤u^γ := Real.rpow_nonneg hu.le _
  apply le_min
  · have hM : min 1 (Lδ*Real.exp (γ*prattSeedConeClock Lη P))≤1 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right hM H₀).trans (by simpa using H)
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) H₀

#print axioms pratt_seed_lower_spread_cone
#print axioms pratt_seed_upper_spread_cone
#print axioms pratt_seed_spread_exact_clock_and_cap
/-- Sharper than the source's D(2P)/D(P)=1+O(1/log P):
when γ≤1 the full target mass after doubling is at most twice
the P-scale target mass, because the logarithm denominator cancels
the permissible capped growth. -/
theorem pratt_seed_spread_cap_double_budget (Lη Lδ γ P : ℝ)
    (hη : 0<Lη) (hδ : 0≤Lδ) (hγ : 0≤γ) (hγ1 : γ≤1) (hP : 1<P) :
    prattSeedConeCap Lδ γ Lη (2*P)*(2*P)/Real.log (2*P) ≤
      2*(prattSeedConeCap Lδ γ Lη P*P/Real.log P) := by
  have hP0 : 0<P := zero_lt_one.trans hP
  have hP2 : 0<2*P := by positivity
  have hl : 0<Real.log P := Real.log_pos hP
  have hl2 : 0<Real.log (2*P) := Real.log_pos (by linarith)
  let r := Real.log (2*P)/Real.log P
  have hr1 : 1≤r := by
    apply (le_div_iff₀ hl).mpr
    simp only [one_mul]
    exact Real.log_le_log hP0 (by linarith)
  have hr0 : 0<r := zero_lt_one.trans_le hr1
  have hT : prattSeedConeClock Lη (2*P)=prattSeedConeClock Lη P+Real.log r := by
    unfold prattSeedConeClock
    dsimp [r]
    rw [Real.log_div hl2.ne' hη.ne',Real.log_div hl.ne' hη.ne',Real.log_div hl2.ne' hl.ne']
    ring
  have hCapNon : 0≤prattSeedConeCap Lδ γ Lη P := by unfold prattSeedConeCap; positivity
  have hD : prattSeedConeCap Lδ γ Lη (2*P)≤prattSeedConeCap Lδ γ Lη P*r := by
    have h₁ : 1≤r^γ := by simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hr1 hγ
    have h₂ : r^γ≤r := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr1 hγ1
    suffices Z : prattSeedConeCap Lδ γ Lη (2*P)≤prattSeedConeCap Lδ γ Lη P*r^γ from
      Z.trans (mul_le_mul_of_nonneg_left h₂ hCapNon)
    unfold prattSeedConeCap
    rw [hT,mul_add,Real.exp_add,←mul_assoc,mul_comm γ (Real.log r),←Real.rpow_def_of_pos hr0]
    by_cases H : Lδ*Real.exp (γ*prattSeedConeClock Lη P)≤1
    · rw [min_eq_right H]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge H),one_mul]
      exact (min_le_left _ _).trans h₁
  rw [show 2*(prattSeedConeCap Lδ γ Lη P*P/Real.log P)=
      (2*prattSeedConeCap Lδ γ Lη P*P)/Real.log P by ring]
  apply (div_le_div_iff₀ hl2 hl).mpr
  have H := mul_le_mul_of_nonneg_right hD (show 0≤2*P*Real.log P by positivity)
  have E : r*Real.log P=Real.log (2*P) := by dsimp [r]; field_simp [hl.ne']
  have E1 : prattSeedConeCap Lδ γ Lη P*r*(2*P*Real.log P)=
      (2*prattSeedConeCap Lδ γ Lη P*P)*Real.log (2*P) := by rw [←E]; ring
  rw [E1] at H
  simpa only [mul_assoc] using H

#print axioms pratt_seed_spread_cap_double_budget

end
end Pratt

