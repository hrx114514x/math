import Suite.PrattResumeIteratesFactorBandPairBudget

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5500000

/-- The actual prime sample and progression count used in the source
Bombieri–Vinogradov paragraph. The error budget uses true φ(d). -/
def prattSeedPrimeDyad (M : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2*M)).filter Nat.Prime

def prattSeedDyadicAPCount (M d : ℕ) : ℕ :=
  ((prattSeedPrimeDyad M).filter (fun p=>p%d=1)).card

def prattSeedBVError (M d : ℕ) : ℝ :=
  |(prattSeedDyadicAPCount M d:ℝ)-((prattSeedPrimeDyad M).card:ℝ)/(d.totient:ℝ)|

def prattSeedBVBudget (M D : ℕ) : ℝ := ∑ d∈Finset.Icc 2 D,prattSeedBVError M d

theorem pratt_factor_band_prime_shift_count (M d : ℕ) (hd : 2≤d) :
    prattFactorBandCount (prattSeedPrimeDyad M) (fun p=>p-1) d=prattSeedDyadicAPCount M d := by
  unfold prattFactorBandCount prattSeedDyadicAPCount
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2
  change d∣p-1 ↔ p%d=1
  constructor
  · intro h
    obtain ⟨r,hr⟩ := h
    have he : p=d*r+1 := by have := hpP.two_le; omega
    rw [he,Nat.add_mod]
    have hd1 : 1<d := by omega
    simp [Nat.mod_eq_of_lt hd1]
  · intro h
    have H := Nat.mod_add_div p d
    rw [h] at H
    exact ⟨p/d,by omega⟩

/-- Exact finite shifted-prime Chebyshev estimate. All analytical
content is isolated in the sum of literal progression errors over
moduli up to D, rather than positing a successful-prefix set. -/
theorem pratt_factor_band_prime_shift_few_count (M D k : ℕ) (P : Finset ℕ)
    (hP : ∀ q∈P,q.Prime) (hD : ∀ q∈P,q≤D)
    (hDD : ∀ q∈P,∀ r∈P,q≠r→q*r≤D)
    (hk : (k:ℝ)≤∑ q∈P,1/((q:ℝ)-1)) :
    let S := prattSeedPrimeDyad M
    let μ := ∑ q∈P,1/((q:ℝ)-1)
    (μ-(k:ℝ))^2*((prattFactorBandFew S P (fun p=>p-1) k).card:ℝ)≤
      (S.card:ℝ)*μ+(3+2*μ)*prattSeedBVBudget M D := by
  dsimp only
  let S := prattSeedPrimeDyad M
  let f (p : ℕ) := p-1
  let w (q : ℕ) : ℝ := 1/((q:ℝ)-1)
  let μ := prattFactorBandMass P w
  have hw (q : ℕ) (hq : q∈P) : 0≤w q := by
    have h2 : (2:ℝ)≤q := by exact_mod_cast (hP q hq).two_le
    exact div_nonneg (by norm_num) (by linarith)
  have hμ : 0≤μ := Finset.sum_nonneg hw
  have hE₁ : prattFactorBandFirstError S P f w≤prattSeedBVBudget M D := by
    unfold prattFactorBandFirstError prattSeedBVBudget
    have hEq : (∑ q∈P,|(prattFactorBandCount S f q:ℝ)-(S.card:ℝ)*w q|)=
      ∑ q∈P,prattSeedBVError M q := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqP := hP q hq
      unfold prattSeedBVError w S f
      rw [pratt_factor_band_prime_shift_count M q hqP.two_le,Nat.totient_prime hqP,
        Nat.cast_sub (show 1≤q from hqP.one_lt.le),Nat.cast_one,mul_one_div]
    rw [hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq=>Finset.mem_Icc.mpr ⟨(hP q hq).two_le,hD q hq⟩)
      (fun _ _ _=>abs_nonneg _)
  have hE₂ : prattFactorBandPairError S P f w≤2*prattSeedBVBudget M D := by
    have hEq : prattFactorBandPairError S P f w=
        ∑ q∈P,∑ r∈P,if q=r then 0 else prattSeedBVError M (q*r) := by
      unfold prattFactorBandPairError
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hd : q=r
      · simp [hd]
      · have hp := hP q hq
        have hpr := hP r hr
        have hQR : 2≤q*r := hp.two_le.trans (Nat.le_mul_of_pos_right _ hpr.pos)
        have hcop := (Nat.coprime_primes hp hpr).mpr hd
        simp only [hd,if_false,prattSeedBVError,w,S,f]
        rw [pratt_factor_band_prime_shift_count M _ hQR,Nat.totient_mul hcop,
          Nat.totient_prime hp,Nat.totient_prime hpr,Nat.cast_mul,
          Nat.cast_sub hp.one_lt.le,Nat.cast_sub hpr.one_lt.le,Nat.cast_one]
        congr 1
        have hq0 : (q:ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
        have hr0 : (r:ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hpr.one_lt.ne')
        field_simp [hq0,hr0]
        <;> ring
    rw [hEq]
    exact pratt_factor_band_ordered_pair_budget P D (prattSeedBVError M) hP
      (fun _=>abs_nonneg _) hDD
  have H := pratt_factor_band_chebyshev S P f w hP hw k hk
  apply H.trans
  have HA := mul_le_mul_of_nonneg_left hE₁ (show 0≤1+2*μ by linarith)
  change _≤(S.card:ℝ)*μ+(3+2*μ)*prattSeedBVBudget M D
  nlinarith only [HA,hE₂]

#print axioms pratt_factor_band_prime_shift_few_count
end
end Pratt
